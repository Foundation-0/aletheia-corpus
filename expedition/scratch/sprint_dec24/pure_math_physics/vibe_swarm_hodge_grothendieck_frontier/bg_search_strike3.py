#!/usr/bin/env python3
"""Background search: exact-Q Strike-3 counterexample pairs on the rank-drop stratum
(A diagonal, B and C slot elements) and related families. Hashes full 84-datasets,
reports collisions with distinct Q8^2. Writes results to strike3_search_results.txt."""
import sys, random, time
from fractions import Fraction
sys.path.insert(0, '.')
from explore_strike3 import mk, unit, ONE, Q8, star, cup3, A1, B1, C1
from itertools import combinations_with_replacement

e = unit
z8 = [Fraction(0)] * 8

def dataset_full(A, B, C):
    V = [ONE, A, B, C, star(A, B), star(B, C), star(C, A)]
    return tuple(cup3(V[i], V[j], V[k]) for i, j, k in combinations_with_replacement(range(7), 3))

def rnd_slot(rng, h=1):
    return [Fraction(rng.randint(-h, h)) for _ in range(8)]

def gen_stratum(rng):
    """A diagonal, B and C pure slot elements (the rank-drop stratum)."""
    A = mk([Fraction(rng.randint(-2, 2)) for _ in range(3)])
    B = mk((0, 0, 0), rnd_slot(rng), rnd_slot(rng), rnd_slot(rng))
    C = mk((0, 0, 0), rnd_slot(rng), rnd_slot(rng), rnd_slot(rng))
    return A, B, C

def gen_stratum_fixedA(rng):
    A = mk((1, 0, -1))
    B = mk((0, 0, 0), rnd_slot(rng), rnd_slot(rng), rnd_slot(rng))
    C = mk((0, 0, 0), rnd_slot(rng), rnd_slot(rng), rnd_slot(rng))
    return A, B, C

def gen_slotC(rng):
    A = mk((0, 0, 0), rnd_slot(rng), rnd_slot(rng), rnd_slot(rng))
    B = mk((0, 0, 0), rnd_slot(rng), rnd_slot(rng), rnd_slot(rng))
    return A, B, mk((1, 0, -1))

def gen_perturb_T1(rng):
    """Small perturbations of the exceptional triple T1."""
    def pert(X):
        return [x + Fraction(rng.randint(-1, 1)) for x in X]
    return pert(A1), pert(B1), pert(C1)

def run(name, gen, n, seed):
    rng = random.Random(seed)
    seen = {}
    collisions = 0
    q8_collisions = 0
    t0 = time.time()
    for i in range(n):
        A, B, C = gen(rng)
        d = dataset_full(A, B, C)
        q = Q8(A, B, C) ** 2
        if d in seen:
            collisions += 1
            q0 = seen[d]
            if q != q0:
                q8_collisions += 1
                print("!!! Q8^2 COLLISION in %s: %s vs %s" % (name, q0, q), flush=True)
                print("    triple1:", seen[d + "triple"] if False else "", flush=True)
        else:
            seen[d] = q
    print("%s: n=%d distinct=%d dataset-collisions=%d Q8^2-collisions=%d (%.0fs)"
          % (name, n, len(seen), collisions, q8_collisions, time.time() - t0), flush=True)
    return q8_collisions

if __name__ == "__main__":
    total = 0
    total += run("stratum(A diag)", gen_stratum, 600, 1)
    total += run("stratum fixedA=(1,0,-1)", gen_stratum_fixedA, 600, 2)
    total += run("slotC (C=diag(1,0,-1))", gen_slotC, 600, 3)
    total += run("perturb-T1", gen_perturb_T1, 600, 4)
    print("TOTAL Q8^2 COLLISIONS:", total, flush=True)
