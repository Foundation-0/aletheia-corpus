#!/usr/bin/env python3
"""Search for Strike #3 counterexamples: two exact triples with equal datasets
different Q8^2. Reads readings: full 84, 20+20, 20+10."""
import sys, time, random
from fractions import Fraction
from itertools import combinations_with_replacement
sys.path.insert(0, '.')
from explore_strike3 import (mk, unit, ONE, add, scale, sub, tr, T, jordan, norm, sharp,
                             cross, cup3, U, triple, H8, G8, Q8, lefschetz_inverse, star,
                             A1, B1, C1, A2, B2, omul, odot, oconj, slots)

HALF = Fraction(1, 2)

def dataset_full(A, B, C):
    V = [ONE, A, B, C, star(A, B), star(B, C), star(C, A)]
    return tuple(cup3(V[i], V[j], V[k]) for i, j, k in combinations_with_replacement(range(7), 3))

def dataset_2010(A, B, C):
    """Weakest reading: 20 numbers of {1,A,B,C} + 10 triples of {sAB,sBC,sCA}."""
    V = [ONE, A, B, C]
    d20 = tuple(cup3(V[i], V[j], V[k]) for i, j, k in combinations_with_replacement(range(4), 3))
    S = [star(A, B), star(B, C), star(C, A)]
    d10 = tuple(cup3(S[i], S[j], S[k]) for i, j, k in combinations_with_replacement(range(3), 3))
    return d20 + d10

def rnd_slot(rng, h=1):
    return [Fraction(rng.randint(-h, h)) for _ in range(8)]

def rnd_triple(rng, h=1, diag=True):
    d = [Fraction(rng.randint(-h, h)) for _ in range(3)] if diag else [Fraction(0)] * 3
    return mk(d, rnd_slot(rng, h), rnd_slot(rng, h), rnd_slot(rng, h))

def search_family(name, gen, n, ds_fn, q8=True):
    t0 = time.time()
    seen = {}
    collisions = []
    rng = random.Random(12345)
    for i in range(n):
        A, B, C = gen(rng)
        d = ds_fn(A, B, C)
        if d in seen:
            A0, B0, C0, q0 = seen[d]
            q = Q8(A, B, C) ** 2
            if q != q0:
                collisions.append((d, (A0, B0, C0, q0), (A, B, C, q)))
                print("COLLISION in", name, "Q8^2:", q0, "vs", q)
        else:
            seen[d] = (A, B, C, Q8(A, B, C) ** 2 if q8 else None)
    print("%s: %d samples, %d distinct datasets, %d collisions, %.1fs" %
          (name, n, len(seen), len(collisions), time.time() - t0))
    return collisions

# family 1: disjoint slots A=(0|a,0,0), B=(0|0,b,0), C=(0|0,0,c)
def gen_disjoint(rng):
    z = [Fraction(0)] * 8
    a = [Fraction(rng.randint(-1, 1)) for _ in range(8)]
    b = [Fraction(rng.randint(-1, 1)) for _ in range(8)]
    c = [Fraction(rng.randint(-1, 1)) for _ in range(8)]
    return mk((0,0,0), a, z, z), mk((0,0,0), z, b, z), mk((0,0,0), z, z, c)

# family 2: slot triples with C = diag(1,0,-1)
def gen_slotC(rng):
    A = mk((0,0,0), rnd_slot(rng), rnd_slot(rng), rnd_slot(rng))
    B = mk((0,0,0), rnd_slot(rng), rnd_slot(rng), rnd_slot(rng))
    return A, B, mk((1, 0, -1))

# family 3: fully random small
def gen_random(rng):
    return rnd_triple(rng), rnd_triple(rng), rnd_triple(rng)

# family 4: fixed (A1,B1), vary C diagonal
def gen_fixedAB_diagC(rng):
    c = [Fraction(rng.randint(-3, 3)) for _ in range(3)]
    return A1, B1, mk(c)

if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    if which in ("all", "1"):
        search_family("disjoint-slots/full84", gen_disjoint, n, dataset_full)
        search_family("disjoint-slots/20+10", gen_disjoint, n, dataset_2010)
    if which in ("all", "2"):
        search_family("slotC/full84", gen_slotC, n, dataset_full)
        search_family("slotC/20+10", gen_slotC, n, dataset_2010)
    if which in ("all", "3"):
        search_family("random/full84", gen_random, n, dataset_full)
    if which in ("all", "4"):
        search_family("fixedAB-diagC/full84", gen_fixedAB_diagC, n, dataset_full)
        search_family("fixedAB-diagC/20+10", gen_fixedAB_diagC, n, dataset_2010)
