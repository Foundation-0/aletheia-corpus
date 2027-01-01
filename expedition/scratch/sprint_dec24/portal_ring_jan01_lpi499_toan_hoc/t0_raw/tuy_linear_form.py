#!/usr/bin/env python3
"""Round-2 answer to the skeptic: the linear form, the point it cuts,
its value on the real window chart and on trineDesign.

The form is a skew coordinate of the chart. It is the linear equation of
Sym inside Herm (gtz Form 35). Slack on every real chart is 0.
"""
import math
import cmath
from itertools import combinations

def jacobi_eigs(A, sweeps=24):
    n = len(A)
    M = [row[:] for row in A]
    for _ in range(sweeps):
        for p in range(n):
            for q in range(p + 1, n):
                if abs(M[p][q]) < 1e-15:
                    continue
                tau = (M[q][q] - M[p][p]) / (2.0 * M[p][q])
                t = math.copysign(1.0, tau) / (abs(tau) + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                for i in range(n):
                    mip, miq = M[i][p], M[i][q]
                    M[i][p] = c * mip - s * miq
                    M[i][q] = s * mip + c * miq
                for j in range(n):
                    mpj, mqj = M[p][j], M[q][j]
                    M[p][j] = c * mpj - s * mqj
                    M[q][j] = s * mpj + c * mqj
    return sorted(M[i][i] for i in range(n))

w = cmath.exp(2j * math.pi / 3)
s2 = math.sqrt(2.0)
trine = [
    (s2, 0j, 1 + 0j), (s2, 0j, w), (s2, 0j, w * w),
    (0j, s2, 1 + 0j), (0j, s2, w), (0j, s2, w * w),
]

def ip(a, b):
    return sum(a[k].conjugate() * b[k] for k in range(3))

# Chart P_cd = (1/6) <g_c, g_d>
P = [[ip(trine[i], trine[j]) / 6 for j in range(6)] for i in range(6)]
print("LINEAR FORM ell(Q) = Im(Q_01)")
print(f"  trine chart Im(P_01) = {P[0][1].imag:.12f}")
print(f"  exact sqrt(3)/12     = {math.sqrt(3)/12:.12f}")
print(f"  trine chart Re(P_01) = {P[0][1].real:.12f}   exact 1/4 = {0.25}")

# skew of each atom gg*
print("atom skew (Im H01, Im H02, Im H12):")
for n, g in enumerate(trine):
    H01 = g[0] * g[1].conjugate()
    H02 = g[0] * g[2].conjugate()
    H12 = g[1] * g[2].conjugate()
    print(f"  {n}: {H01.imag:.8f}  {H02.imag:.8f}  {H12.imag:.8f}")
print(f"  exact |Im H02| on L1 = sqrt(6)/2 = {math.sqrt(6)/2:.8f}")
print(f"  trace-1 |Im M02|     = sqrt(6)/6 = {math.sqrt(6)/6:.8f}")

# real window chart from ClassRouteCost, copied from skeptic/probe_round1.py
B = [
    [-1, -1, 1, 1, 1, 0],
    [-1, 0, -1, -1, 1, -1],
    [1, -1, 0, -1, 1, 1],
    [1, -1, -1, 1, 0, -1],
    [1, 1, 1, 0, 1, -1],
    [0, -1, 1, -1, -1, -1],
]
sq5 = math.sqrt(5)
WP = [[(0.5 if i == j else 0.0) + (sq5 / 10) * B[i][j] for j in range(6)] for i in range(6)]
Ww = [1 / 6 - sq5 / 30, 1 / 6 - sq5 / 30, 1 / 6 - sq5 / 30,
      1 / 6 + sq5 / 15, 1 / 6 + sq5 / 15, 1 / 6 - sq5 / 30]
wvals = []
active = [{0, 3, 5}, {0, 4, 5}, {1, 2, 3}, {1, 2, 4}]
active_vals = []
for C in combinations(range(6), 3):
    idx = list(C)
    block = [[WP[idx[a]][idx[b]] - (Ww[idx[a]] if a == b else 0.0) for b in range(3)] for a in range(3)]
    lv = jacobi_eigs(block)[0]
    wvals.append((lv, C))
    if set(C) in active:
        active_vals.append(lv)
print("REAL window chart")
print(f"  ell = Im(WP_01) = 0  (WP is real; every entry {WP[0][1]:.8f} is real)")
print(f"  chart objective {max(v for v, _ in wvals):.8f}")
print(f"  four active blocks {[round(v, 8) for v in active_vals]}")
print(f"  kernel level (2-sqrt5)/6 = {(2-sq5)/6:.8f}")
print(f"  half-space Im(Q_01) <= 0 : trine slack {P[0][1].imag:.8f} (violates), window slack 0")

# arc-field: smooth function of one real sagitta. Not a positive-dim singular locus.
def segment_exact(v):
    return math.acos(1 - v) - (1 - v) * math.sqrt(2 * v - v * v)

def segment_book(v):
    c = 2 * math.sqrt(2 * v - v * v)
    return (c * v + v * v) / 2

print("ARC-FIELD (unit circle), scalar shortfall, not a Lê stratum")
for v in (0.05, 0.10, 0.20, 0.50, 1.0):
    e = segment_book(v) - segment_exact(v)
    rel = e / segment_exact(v)
    print(f"  v={v:.2f} book-exact={e:.6f} rel={rel:.4f}")
# derivative by symmetric difference: not identically zero
def err(v):
    return segment_book(v) - segment_exact(v)
for v in (0.2, 0.5, 0.8):
    h = 1e-6
    d = (err(v + h) - err(v - h)) / (2 * h)
    print(f"  e'({v}) ≈ {d:.6f}")
