#!/usr/bin/env python3
"""Investigate dataset collisions in the disjoint-slot family: why do they collide,
and does Q8^2 always agree?"""
import sys, random
from fractions import Fraction
sys.path.insert(0, '.')
from explore_strike3 import mk, ONE, Q8, star, cup3, T
from itertools import combinations_with_replacement

def dataset_full(A, B, C):
    V = [ONE, A, B, C, star(A, B), star(B, C), star(C, A)]
    return tuple(cup3(V[i], V[j], V[k]) for i, j, k in combinations_with_replacement(range(7), 3))

def gen_disjoint(rng):
    z = [Fraction(0)] * 8
    a = [Fraction(rng.randint(-1, 1)) for _ in range(8)]
    b = [Fraction(rng.randint(-1, 1)) for _ in range(8)]
    c = [Fraction(rng.randint(-1, 1)) for _ in range(8)]
    return mk((0,0,0), a, z, z), mk((0,0,0), z, b, z), mk((0,0,0), z, z, c), (a, b, c)

rng = random.Random(12345)
seen = {}
print("colliding pairs (dataset equal):")
count = 0
for i in range(400):
    A, B, C, abc = gen_disjoint(rng)
    d = dataset_full(A, B, C)
    q = Q8(A, B, C) ** 2
    if d in seen:
        count += 1
        A0, B0, C0, abc0, q0 = seen[d]
        # describe the collision
        def nz(v):
            return tuple(int(x) for x in v if x != 0)
        print("  #%d Q8^2 %s vs %s | a:%s b:%s c:%s  ||  a:%s b:%s c:%s" %
              (count, q0, q, nz(abc0[0]), nz(abc0[1]), nz(abc0[2]), nz(abc[0]), nz(abc[1]), nz(abc[2])))
    else:
        seen[d] = (A, B, C, abc, q)
print("total dataset collisions:", count, "of 400 samples; distinct:", len(seen))
