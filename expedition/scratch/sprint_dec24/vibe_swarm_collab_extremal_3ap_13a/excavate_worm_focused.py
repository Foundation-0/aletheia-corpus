"""Focused worm parameter search — quick targeted scan."""
from fractions import Fraction as Q
from excavate_worm_search import compute_obstruction, A
import time

t0 = time.time()
best = Q(0)
best_params = None
count = 0

def try_params(a,b,c,d, tag=""):
    global best, best_params, count
    if a+b >= 10000000 or a<=0 or b<=0:
        return
    count += 1
    r = compute_obstruction(a,b,c,d)
    av = r[0]
    if av > best:
        best = av
        best_params = (a,b,c,d)
        print(f"  NEW BEST {tag} a={a} b={b} c={c} d={d}: A*v={float(av):.15f} ratio={float(av/A):.10f}")

# Baseline
r = compute_obstruction(1147832, 1147832, -681096, -681096)
best = r[0]
best_params = (1147832, 1147832, -681096, -681096)
print(f"Baseline: A*v={float(best):.15f} ratio={float(best/A):.10f}")
print(f"Target A={float(A):.15f}")
print()

# 1. Fine scan of 'a' around baseline (symmetric)
print("=== Fine 'a' scan (a=b, c=d=-681096) ===")
for a in range(1140000, 1160000, 2000):
    try_params(a, a, -681096, -681096, "a-scan")

# 2. Fine scan of 'c' around baseline (symmetric)
print("=== Fine 'c' scan (a=b=1147832, c=d) ===")
for c in range(-700000, -660000, 2000):
    try_params(1147832, 1147832, c, c, "c-scan")

# 3. 2D grid: a × c
print("=== 2D grid a×c (a=b, c=d) ===")
for a in range(1130000, 1170000, 8000):
    for c in range(-710000, -650000, 8000):
        try_params(a, a, c, c, "grid")

# 4. Near-straight: very small end segments
print("=== Near-straight (tiny a=b) ===")
for a in [1000, 5000, 10000, 20000, 50000, 100000]:
    for c in range(-1500000, 500000, 100000):
        try_params(a, a, c, c, "near-straight")

# 5. Asymmetric lengths
print("=== Asymmetric a≠b ===")
for a in [800000, 1000000, 1147832, 1300000, 1500000]:
    for b in [800000, 1000000, 1147832, 1300000, 1500000]:
        try_params(a, b, -681096, -681096, "asym-ab")

# 6. Asymmetric angles
print("=== Asymmetric c≠d ===")
for c in [-800000, -681096, -500000, -300000, 0, 300000]:
    for d in [-800000, -681096, -500000, -300000, 0, 300000]:
        try_params(1147832, 1147832, c, d, "asym-cd")

# 7. One segment dominant (a very large, b very small)
print("=== Dominant first segment ===")
for a in [3000000, 5000000, 7000000, 9000000]:
    for b in [10000, 50000, 100000, 500000]:
        for c in [-800000, -400000, 0, 400000, 800000]:
            try_params(a, b, c, c, "dominant")

# 8. Opposite angles (c = -d)
print("=== Opposite angles c=-d ===")
for a in [500000, 1000000, 1147832, 1500000, 2000000]:
    for c in range(-900000, 100000, 100000):
        try_params(a, a, c, -c, "opposite")

elapsed = time.time() - t0
print()
print(f"=== DONE ({elapsed:.1f}s, {count} evals, {elapsed/max(count,1):.3f}s/eval) ===")
print(f"Best A*v = {float(best):.15f}")
print(f"Best params = {best_params}")
print(f"Ratio to A = {float(best/A):.15f}")
print(f"Gap = {float(A-best):.15e}")
