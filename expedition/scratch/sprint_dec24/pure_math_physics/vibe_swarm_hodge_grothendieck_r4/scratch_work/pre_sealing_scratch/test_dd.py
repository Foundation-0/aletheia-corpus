#!/usr/bin/env python3
"""Validate DD loop against brute-force vertex enumeration on small random cases."""
import random
import sys
from fractions import Fraction as F
from itertools import combinations
from math import gcd

sys.path.insert(0, ".")
from hull_dd import dd_run, solve_system, dot_int, rank_int, cube_init, find_box


def brute_vertices(C, d):
    """All vertices of {y in Q^d : <y,C[i]> <= 2} by enumerating d-subsets."""
    n = len(C)
    verts = {}
    for S in combinations(range(n), d):
        rows = [C[i] for i in S]
        if rank_int(rows) < d:
            continue
        sol = solve_system(rows, [2] * d)
        if sol is None:
            continue
        X, D = sol
        if all(dot_int(X, C[j]) <= 2 * D for j in range(n)):
            A = frozenset(j for j in range(n) if dot_int(X, C[j]) == 2 * D)
            if len(A) >= d and rank_int([C[j] for j in A]) == d:
                if (X, D) in verts:
                    verts[(X, D)] = verts[(X, D)] | A
                else:
                    verts[(X, D)] = A
    return verts


def rand_constraints(rng, d, n, bound=3):
    C = []
    # ensure bounded: include ±2e_i box
    for i in range(d):
        for s in (1, -1):
            w = [0] * d
            w[i] = 2 * s
            C.append(tuple(w))
    while len(C) < n:
        w = tuple(rng.randint(-bound, bound) for _ in range(d))
        if any(w) and w not in C:
            C.append(w)
    return C


def main():
    rng = random.Random(12345)
    for trial in range(6):
        d = rng.choice([3, 4, 5])
        n = rng.randint(d + 4, d + 10)
        C = rand_constraints(rng, d, n)
        # DD: init with box (first 2d constraints), then add the rest
        box = list(range(2 * d))
        # cube init in d dims
        import itertools
        init = {}
        for signs in itertools.product((1, -1), repeat=d):
            X = tuple(signs)
            A = frozenset(i for i in box if dot_int(X, C[i]) == 2)
            init[(X, 1)] = A
        # dd_run assumes 8-dim solve; write a d-dim variant inline
        verts = dict(init)
        for k in range(2 * d, len(C)):
            w = C[k]
            kept = {}
            removed = []
            for key, A in verts.items():
                X, D = key
                val = dot_int(X, w) - 2 * D
                if val > 0:
                    removed.append((key, A))
                else:
                    if val == 0:
                        A = A | {k}
                    kept[key] = A
            cands = {}
            for key, A in removed:
                for S in combinations(sorted(A), d - 1):
                    if k in S:
                        continue
                    sol = solve_system([C[i] for i in S] + [w], [2] * d)
                    if sol is None:
                        continue
                    Xn, Dn = sol
                    if all(dot_int(Xn, C[j]) <= 2 * Dn for j in range(k + 1)):
                        A_x = frozenset(j for j in range(k + 1)
                                        if dot_int(Xn, C[j]) == 2 * Dn)
                        if len(A_x) >= d and rank_int([C[j] for j in A_x]) == d:
                            if (Xn, Dn) in cands:
                                cands[(Xn, Dn)] |= A_x
                            else:
                                cands[(Xn, Dn)] = A_x
            for key, A in cands.items():
                if key in kept:
                    kept[key] |= A
                else:
                    kept[key] = A
            verts = kept
        bf = brute_vertices(C, d)
        same = set(verts.keys()) == set(bf.keys())
        print("trial %d: d=%d n=%d DD=%d brute=%d match=%s"
              % (trial, d, n, len(verts), len(bf), same))
        if not same:
            print("  DD-only:", set(verts.keys()) - set(bf.keys()))
            print("  brute-only:", set(bf.keys()) - set(verts.keys()))
            return


if __name__ == "__main__":
    main()
