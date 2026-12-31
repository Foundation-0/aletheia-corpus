import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
import verify_v2_independent as V
Q = V.Q

def search(exclude_scalar, qmin):
    pdS = []
    for a in range(-2, 3):
        for b in range(-2, 3):
            for c in range(-2, 3):
                M = [[Q(a), Q(b)], [Q(b), Q(c)]]
                if V.is_pd2(M):
                    pdS.append(((a, b, c), M))
    phiQ = {}
    for p11 in range(-2, 3):
        for p12 in range(-2, 3):
            for p21 in range(-2, 3):
                for p22 in range(-2, 3):
                    if exclude_scalar and p11 == p22 and p12 == 0 and p21 == 0:
                        continue
                    phiI = ((p11, p12), (p21, p22))
                    phi = [[Q(p11), Q(p12)], [Q(p21), Q(p22)]]
                    lst = []
                    for (abc, Qm2) in pdS:
                        q = V.similitude_q(phi, Qm2) if hasattr(V, "similarity_q") else V.similitude_q(phi, Qm2)
                        if q is not None and q > qmin:
                            lst.append((abc, q))
                    if lst:
                        phiQ[phiI] = (phi, lst)
    best = None
    bestdata = None
    for g11 in range(1, 4):
        for g12 in range(-3, 4):
            for g22 in range(1, 4):
                G = [[Q(g11), Q(g12)], [Q(g12), Q(g22)]]
                dG = V.det2(G)
                if dG >= 0:
                    continue
                if best is not None and dG <= best:
                    continue
                for phiI, (phi, lst) in phiQ.items():
                    qG = V.similitude_q(phi, G)
                    if qG is None or qG <= qmin:
                        continue
                    best = dG
                    bestdata = ((g11, g12, g22), phiI, lst[0], qG)
    return best, bestdata, len(phiQ)

for (excl, qmin, label) in [(False, 0, "scalar allowed, q>0"),
                            (False, 1, "scalar allowed, q>1"),
                            (True, 1, "non-scalar phi, q>1")]:
    best, bd, nphi = search(excl, qmin)
    print(label + ": best det G = " + str(best) + " phi-space=" + str(nphi))
    if bd:
        print("   G=" + str(bd[0]) + " phi=" + str(bd[1]) + " Q=" + str(bd[2][0]) + " q=" + str(bd[2][1]) + " q_G=" + str(bd[3]))
