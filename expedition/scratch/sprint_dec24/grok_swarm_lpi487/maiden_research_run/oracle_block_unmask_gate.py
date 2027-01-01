#!/usr/bin/env python3
"""24-token block. t=(I-11^T/N)(x/gamma) is Alike centering, not ker J.
eps=0 complement is P=I-uu^T/(u·u). k=3 ceiling is 1/N**2."""
from fractions import Fraction as Q
N, K, M = 24, 3, 8
CEIL = Q(1, N ** (K - 1))
A, ALPHA = Q(6), Q(1)
G = [Q(N + i, N) for i in range(N)]
Y = [Q(1) if i % 3 == 0 else Q(-1) for i in range(N)]
ETA = [(Q(1) if Y[i] < 0 and i >= N - M else Q(-1) if Y[i] > 0 and i < M else Q(0)) for i in range(N)]
X = [A * G[i] + ALPHA * Y[i] + CEIL * G[i] * ETA[i] for i in range(N)]
Z = [X[i] / G[i] for i in range(N)]
MU = sum(Z) / N
T = [Z[i] - MU for i in range(N)]
TRUE = {i for i in range(N) if Y[i] > 0}

def dot(a, b):
    return sum(p * q for p, q in zip(a, b))

def proj_off(v, axis):
    c = dot(v, axis) / dot(axis, axis)
    return [v[i] - c * axis[i] for i in range(N)]

def topm(score):
    return set(sorted(range(N), key=lambda i: (score[i], Q(-i)), reverse=True)[:M])

def err(pred):
    return len(pred.symmetric_difference(TRUE))

def swaps(score, start):
    sel, n, gmin = set(start), 0, min(G)
    while True:
        best = None
        for i in sel:
            for j in range(N):
                if j in sel:
                    continue
                gain = (score[j] - score[i]) - CEIL * (G[i] + G[j]) / gmin
                if gain > 0 and (best is None or gain > best[0]):
                    best = (gain, i, j)
        if best is None:
            return sel, n
        _, i, j = best
        sel.remove(i)
        sel.add(j)
        n += 1

PZT = proj_off(T, Z)
PXX = proj_off(X, X)
D = [a - b for a, b in zip(proj_off(Y, [Q(1)] * N), proj_off(Y, Z))]
IND = topm(X)
AL, na = swaps(T, IND)
RM, nr = swaps(PZT, IND)
ONES = [Q(1)] * N
print("lines_ok", N)
print("z0", Z[0])
print("z1", Z[1])
print("t_dot_z", dot(T, Z))
print("t_norm2", dot(T, T))
print("PxX", dot(PXX, PXX))
print("P1Y_minus_PzY", dot(D, D))
print("c_tz", dot(T, Z) / dot(Z, Z))
print("ceiling", CEIL)
print("ind_err", err(IND), "unconst_err", err({i for i in range(N) if X[i] >= 0}))
print("alike", na, err(AL), err(IND) - err(AL), sorted(AL))
print("pzt", nr, err(RM), err(IND) - err(RM), sorted(RM))
print("tie_PxX", err(topm(PXX)), sorted(topm(PXX)))
print("gap_alike", min(T[i] for i in TRUE) - max(T[i] for i in range(N) if i not in TRUE))
print("gap_pzt", min(PZT[i] for i in TRUE) - max(PZT[i] for i in range(N) if i not in TRUE))
print("ind_set", sorted(IND))
print("pzt_minus_t_parallel_ones", all(PZT[i] - (Q(1) - dot(T, Z) / dot(Z, Z)) * T[i] == PZT[0] - (Q(1) - dot(T, Z) / dot(Z, Z)) * T[0] for i in range(N)))
