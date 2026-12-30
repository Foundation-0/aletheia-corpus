#!/usr/bin/env python3
"""EXPLORATION ONLY (non-certifying; uses floats for speed).

Question: is 4/27 (Paper VI eq:glennie_max, a maximum over a 6-parameter family) also an
upper bound for the operational Glennie witness over ALL triples of spin-1 observables
(spectrum {+1,0,-1}) in J3(O)?  We search over zero-diagonal elements
X = offdiag(a,b,c), a,b,c in O, with the cubic norm N(X)=0 enforced by orthogonal
projection of c (N is linear in c when the diagonal is zero); then the spectrum is
{+l,0,-l}, l^2 = |a|^2+|b|^2+|c|^2, and the spin-1-normalised witness is Q/(lA lB lC)^3.
Any hit is re-certified with exact rationals in verify_glennie_j3o.py (check c10).

Usage: python3 -I -B explore_global_max.py <path/to/verify_glennie_j3o.py> [seed] [iters] [paper|random|paperrot|randomrot|file] [start.json]
"""
import importlib.util
import json
import math
import random
import sys
from fractions import Fraction as F

spec = importlib.util.spec_from_file_location("vg", sys.argv[1])
vg = importlib.util.module_from_spec(spec)
spec.loader.exec_module(vg)
seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
iters = int(sys.argv[3]) if len(sys.argv) > 3 else 1500
rnd = random.Random(seed)

O = vg.Alg(8)
O.zero = lambda: (0.0,) * 8
O.one = lambda: (1.0,) + (0.0,) * 7
J = vg.Herm(O, 3)
KEYS = {"12": (0, 1), "23": (1, 2), "13": (0, 2)}


def mk(p):  # p: 24 floats -> zero-diagonal element with N=0
    a, b, c = list(p[0:8]), list(p[8:16]), list(p[16:24])
    def M(cc):
        return J.build([0.0, 0.0, 0.0], {(1, 2): tuple(a), (0, 2): tuple(b), (0, 1): tuple(cc)})
    w = []
    for k in range(8):
        ek = [0.0] * 8
        ek[k] = 1.0
        w.append(J.charpoly(M(ek))[2])
    ww = sum(x * x for x in w)
    if ww > 0:
        t = sum(ci * wi for ci, wi in zip(c, w)) / ww
        c = [ci - t * wi for ci, wi in zip(c, w)]
    X = M(c)
    s = sum(x * x for x in a) + sum(x * x for x in b) + sum(x * x for x in c)
    return X, s, a, b, c


def rot3(u):
    # Cayley transform of a skew matrix -> SO(3) (real; an F4 automorphism by conjugation)
    x, y, z = u
    K = [[0.0, -z, y], [z, 0.0, -x], [-y, x, 0.0]]
    n2 = x * x + y * y + z * z
    # (I-K)^{-1}(I+K) closed form for 3x3 skew: I + 2(K + K^2)/(1+n2)
    K2 = [[sum(K[i][k] * K[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    return [[(1.0 if i == j else 0.0) + 2 * (K[i][j] + K2[i][j]) / (1 + n2) for j in range(3)] for i in range(3)]


def conj_rot(X, R):
    # X -> R X R^T with real R: entries are octonions, real scalars commute/associate with all
    out = J.zero()
    for i in range(3):
        for j in range(3):
            acc = O.zero()
            for k in range(3):
                for l in range(3):
                    acc = O.add(acc, O.scale(R[i][k] * R[j][l], X[k][l]))
            out[i][j] = acc
    return out


def qn(params):
    Xs = [mk(params[24 * i: 24 * i + 24]) for i in range(3)]
    if ROT:
        Xs = [(conj_rot(Xs[i][0], rot3(params[72 + 3 * i: 75 + 3 * i])),) + Xs[i][1:] for i in range(3)]
    q = J.Qop(Xs[0][0], Xs[1][0], Xs[2][0])
    s = Xs[0][1] * Xs[1][1] * Xs[2][1]
    return q / s ** 1.5, Xs


def paper_start():
    r = math.sqrt
    p = [0.0] * 72
    # A = a1 F12(e1) + a2 F23(1)
    p[16 + 1] = r(2 / 3); p[0] = r(1 / 3)
    # B = b1 F12(e2) + b2 F31(1)   (F31(u) puts conj(u) at (1,3))
    p[24 + 16 + 2] = r(1 / 2); p[24 + 8] = r(1 / 2)
    # C = c1 F23(e4) + c2 F31(e2) + c3 F12(1)
    p[48 + 4] = r(2 / 3); p[48 + 8 + 2] = -r(1 / 6); p[48 + 16] = r(1 / 6)
    return p


mode = sys.argv[4] if len(sys.argv) > 4 else "paper"
ROT = mode.endswith("rot")
if mode.startswith("file"):
    with open(sys.argv[5]) as fh:
        best = json.load(fh)["best_params"]
    ROT = len(best) == 81
elif mode.startswith("paper"):
    best = paper_start() + ([rnd.gauss(0, 0.3) for _ in range(9)] if ROT else [])
else:
    best = [rnd.gauss(0, 1) for _ in range(72 + (9 if ROT else 0))]
bv, _ = qn(best)
if bv < 0:  # S3-antisymmetry: swapping A,B flips the sign
    best = best[24:48] + best[0:24] + best[48:72] + (best[75:78] + best[72:75] + best[78:81] if ROT else [])
    bv = -bv
log = {"start_value": bv, "four_over_27": 4 / 27, "trace": []}
step = 0.05 if mode.startswith("paper") else (0.01 if mode.startswith("file") else 0.3)
for it in range(iters):
    cand = [x + rnd.gauss(0, step) for x in best]
    v, _ = qn(cand)
    if v > bv:
        best, bv = cand, v
    if it % 100 == 0:
        log["trace"].append((it, bv))
        step = max(step * 0.85, 0.0005 if mode.startswith("file") else 0.004)
log["best_value"] = bv
log["best_params"] = best
print(json.dumps({k: log[k] for k in ("start_value", "four_over_27", "best_value")}))
print(json.dumps(log["trace"]))
with open("explore_global_max_%s_seed%d.json" % (mode, seed), "w") as fh:
    json.dump(log, fh)
