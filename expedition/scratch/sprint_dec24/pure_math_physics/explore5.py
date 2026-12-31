#!/usr/bin/env python3
"""Exploration part 5: fixed oracle Gram loop + timing measurement."""
import sys, time
sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/butson_nonabelian_group_cores_bh15_bh17")
import independent_oracle as O
import verify_butson_nonabelian as V

def fixed_matrix_check(control, shape=(3,)):
    e, o, action, twist = min(control["hits"])
    add, _ = O.finite_half(shape)
    size = 2 * len(add)
    order = size + 1
    word = e + o
    body = []
    for row in range(size):
        body.append(tuple(word[next(x for x in range(size)
                                    if O.multiply_extension(add, action, twist, x, j) == row)]
                          for j in range(size)))
    matrix = ((0,) * order,) + tuple((0,) + row for row in body)
    adjoint = tuple(tuple(O.conjugate(O.ROOTS[a]) for a in col) for col in zip(*matrix))
    for i, row in enumerate(matrix):
        for j in range(order):
            entry = tuple(map(sum, zip(*(O.multiply(O.ROOTS[a], adjoint[k][j])
                                         for k, a in enumerate(row)))))
            assert entry == ((order, 0, 0, 0) if i == j else O.ZERO), (i, j, entry)
    return matrix

# N=7 control still passes with fixed loop
case = O.replay((3,))
m7 = fixed_matrix_check(case)
print("N=7 fixed Gram OK; matrix matches shipped:", m7 == O.matrix_check(case))

# N=9 twisted control passes with fixed loop
add4, inv4 = O.finite_half((4,))
fact = tuple(inv4[i] for i in range(4))
m9 = fixed_matrix_check({"hits": [((4, 0, 8, 0), (4, 8, 8, 4), fact, 2)]}, (4,))
print("N=9 fixed Gram OK")
# and the OLD loop fails on N=9 (confirming the latent bug matters)
try:
    e, o, action, twist = (4, 0, 8, 0), (4, 8, 8, 4), fact, 2
    add, _ = O.finite_half((4,))
    size = 8
    word = e + o
    body = [tuple(word[next(x for x in range(size) if O.multiply_extension(add, action, twist, x, j) == row)]
                  for j in range(size)) for row in range(size)]
    matrix = ((0,) * 9,) + tuple((0,) + r for r in body)
    adjoint = tuple(tuple(O.conjugate(O.ROOTS[a]) for a in col) for col in zip(*matrix))
    bad = 0
    for i, row in enumerate(matrix):
        for j, col in enumerate(adjoint):
            entry = tuple(map(sum, zip(*(O.multiply(O.ROOTS[a], b) for a, b in zip(row, col)))))
            if entry != ((9, 0, 0, 0) if i == j else O.ZERO):
                bad += 1
    print("old loop bad entries on N=9:", bad)
except Exception as ex:
    print("old loop error:", ex)

# timings for search topic candidates
t0 = time.perf_counter(); O.replay((7,)); t1 = time.perf_counter()
print(f"oracle replay (7,): {t1-t0:.2f}s")
t0 = time.perf_counter(); O.replay((8,)); t1 = time.perf_counter()
print(f"oracle replay (8,): {t1-t0:.2f}s")
t0 = time.perf_counter(); V.run_case((7,), V.EXPECTED[1]); t1 = time.perf_counter()
print(f"primary run_case (7,): {t1-t0:.2f}s")
t0 = time.perf_counter(); V.run_case((8,), V.EXPECTED[2]); t1 = time.perf_counter()
print(f"primary run_case (8,): {t1-t0:.2f}s")
t0 = time.perf_counter()
r7 = O.replay((7,)); r8 = O.replay((8,))
O.cover([r7, r8]) if False else None
t1 = time.perf_counter()
print(f"oracle (7,)+(8,) total: {t1-t0:.2f}s")
