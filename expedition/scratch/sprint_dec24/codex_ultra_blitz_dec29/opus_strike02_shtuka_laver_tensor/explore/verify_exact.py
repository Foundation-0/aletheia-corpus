"""Zero-float exact verification of the Laver A_3 tensor rank-13 upper bound.

Checks, in pure integer arithmetic (no floats anywhere):
  1. The Laver table A_3 from laver.py matches the lvN table hardcoded in LaverPart.lean.
  2. The 13-term rank-1 decomposition D from gen_laver.py sums EXACTLY to the
     Laver multiplication tensor T[p][q][r] = [p*q == r]  (entry-by-entry, == 0 residual).
  3. A_3 satisfies the left-distributive law exactly.
"""
import sys
from fractions import Fraction
sys.path.insert(0, '.')
from laver import laver, check_ld

N = 8
L = laver(3)
assert check_ld(L, N), "Laver table fails left-distributivity"

# ---- 1. table in LaverPart.lean (lvN, 0-indexed labels) ----
lvN_lean = [
    [1,3,5,7,1,3,5,7],
    [2,3,6,7,2,3,6,7],
    [3,7,3,7,3,7,3,7],
    [4,5,6,7,4,5,6,7],
    [5,7,5,7,5,7,5,7],
    [6,7,6,7,6,7,6,7],
    [7,7,7,7,7,7,7,7],
    [0,1,2,3,4,5,6,7],
]
rows_py = [[L[p+1][q+1]-1 for q in range(N)] for p in range(N)]
assert rows_py == lvN_lean, "lvN table in Lean does not match laver.py"
print("1. Laver table A_3 matches Lean lvN: OK (left-distributive: OK)")

# ---- 2. the 13-term witness from gen_laver.py, exact integer check ----
# Tensor entry T[p][q][r] = 1 if rows[p][q] == r else 0.
T = [[[1 if rows_py[p][q] == r else 0 for r in range(N)] for q in range(N)] for p in range(N)]

def lin(v, idx):
    # coefficient vector of sum_{i in idx} v_i
    return [1 if i in idx else 0 for i in range(N)]

def diff(a, b):
    # coefficient vector of (w_a - w_b)
    c = [0]*N; c[a] = 1; c[b] = -1
    return c

D = [
    (lin('x', range(8)), lin('y', range(8)), diff(7, -1) if False else [0,0,0,0,0,0,0,1]),
    ([0,0,0,0,0,0,0,1], lin('y', [3]), diff(3, 7)),
    ([0,0,0,0,0,0,0,1], lin('y', [2]), diff(2, 6)),
    ([0,0,0,0,0,0,0,1], lin('y', [1]), diff(1, 5)),
    ([0,0,0,0,0,0,0,1], lin('y', [0]), diff(0, 4)),
    (lin('x', [0,1]), lin('y', [1,5]), diff(3, 7)),
    (lin('x', [3,7]), lin('y', [1,5]), diff(5, 7)),
    (lin('x', [0,4]), lin('y', [0,2,4,6]), diff(5, 7)),
    (lin('x', [1,3,5,7]), lin('y', [0,2,4,6]), diff(6, 7)),
    (lin('x', [2]), lin('y', [0,2,4,6]), diff(3, 7)),
    (lin('x', [0]), lin('y', [0,4]), diff(1, 5)),
    (lin('x', [1]), lin('y', [0,4]), diff(2, 6)),
    (lin('x', [3,7]), lin('y', [0,4]), diff(4, 6)),
]
assert len(D) == 13

# residual[p][q][r] = T[p][q][r] - sum_terms a_p * b_q * c_r   (exact ints)
maxabs = 0
bad = []
for p in range(N):
    for q in range(N):
        for r in range(N):
            s = sum(a[p]*b[q]*c[r] for a, b, c in D)
            res = T[p][q][r] - s
            if res != 0:
                bad.append((p, q, r, T[p][q][r], s))
            maxabs = max(maxabs, abs(res))

if bad:
    print("2. FAIL: residual nonzero at", len(bad), "entries, e.g.", bad[:5])
    sys.exit(1)
print("2. 13-term witness residual == 0 at all 512 entries (exact int arithmetic): OK")

# ---- 3. cross-check with Fraction (rational) arithmetic, same witness ----
Tf = [[[Fraction(T[p][q][r]) for r in range(N)] for q in range(N)] for p in range(N)]
Df = [([Fraction(x) for x in a], [Fraction(x) for x in b], [Fraction(x) for x in c]) for a, b, c in D]
for p in range(N):
    for q in range(N):
        for r in range(N):
            s = sum(a[p]*b[q]*c[r] for a, b, c in Df)
            assert Tf[p][q][r] - s == 0, (p, q, r)
print("3. Same witness verified == 0 in Fraction arithmetic at all 512 entries: OK")

print("ALL EXACT CHECKS PASSED: rank(A_3 tensor) <= 13 certified by explicit integer witness.")
