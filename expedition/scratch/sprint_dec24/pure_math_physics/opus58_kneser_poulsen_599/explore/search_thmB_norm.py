# EXPLORATION ONLY (floats allowed here; nothing in this file is a certificate).
# Search for a d=3 two-rigid-body configuration in which every changed cross wall
# is "lower-bound-only" (radical foot strictly power-owned by every other ball)
# along the leapfrog interpolation D(s) = (1-s) D + s D'.
import math, random, sys

random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
n1, n2 = 4, 3
N = n1 + n2

def rot(axis, ang):
    x, y, z = axis
    nrm = math.sqrt(x*x+y*y+z*z); x, y, z = x/nrm, y/nrm, z/nrm
    c, s = math.cos(ang), math.sin(ang); C = 1-c
    return [[c+x*x*C, x*y*C-z*s, x*z*C+y*s],
            [y*x*C+z*s, c+y*y*C, y*z*C-x*s],
            [z*x*C-y*s, z*y*C+x*s, c+z*z*C]]

def unpack(v):
    P = [v[3*i:3*i+3] for i in range(N)]
    R2 = [v[3*N+i] for i in range(N)]
    ax = v[4*N:4*N+3]; ang = v[4*N+3]; tau = v[4*N+4:4*N+7]
    Rm = rot(ax, ang)
    Q = [list(p) for p in P[:n1]]
    for p in P[n1:]:
        Q.append([sum(Rm[r][c]*p[c] for c in range(3)) + tau[r] for r in range(3)])
    return P, Q, R2

def d2(a, b):
    return sum((x-y)**2 for x, y in zip(a, b))

def phi(Ds, r2, i, j, l):
    Dij, Dil, Djl = Ds[(min(i,j),max(i,j))], Ds[(min(i,l),max(i,l))], Ds[(min(j,l),max(j,l))]
    return 2*Dij*(r2[l]-r2[i]-Dil) - (Dij + r2[i] - r2[j])*(Djl - Dil - Dij)

def score(v):
    P, Q, r2 = unpack(v)
    if min(r2) <= 0.05: return -1e9, None
    D0 = {(i,j): d2(P[i],P[j]) for i in range(N) for j in range(i+1,N)}
    D1 = {(i,j): d2(Q[i],Q[j]) for i in range(N) for j in range(i+1,N)}
    worst = 1e9
    S = sum(r2)/N
    mD = min(D0.values())
    worst = min(worst, (mD - 0.05*S)/S)
    # expansion
    for k in D0:
        worst = min(worst, (D1[k]-D0[k])/S)
    # common point: centroid-ish point x0 must lie in all balls at time 0 (so N_ij = all)
    c = [sum(p[t] for p in P)/N for t in range(3)]
    for i in range(N):
        worst = min(worst, (r2[i] - d2(c, P[i]))/S)
    cross = [(i,j) for i in range(n1) for j in range(n1,N)]
    for (i,j) in cross:
        for s in [0.0, 0.25, 0.5, 0.75, 1.0]:
            Ds = {k: (1-s)*D0[k] + s*D1[k] for k in D0}
            for l in range(N):
                if l in (i,j): continue
                worst = min(worst, phi(Ds, r2, i, j, l)/(S*S))
    return worst, (P, Q, r2)

best = None; bestv = None
for restart in range(40):
    v = [random.uniform(-2,2) for _ in range(3*N)] + [random.uniform(1,6) for _ in range(N)] \
        + [random.uniform(-1,1) for _ in range(3)] + [random.uniform(-1,1)] + [random.uniform(-1,1) for _ in range(3)]
    sc, _ = score(v)
    step = 0.5
    for it in range(4000):
        w = list(v)
        k = random.randrange(len(w)); w[k] += random.gauss(0, step)
        if random.random() < 0.3:
            k2 = random.randrange(len(w)); w[k2] += random.gauss(0, step)
        s2, _ = score(w)
        if s2 >= sc:
            v, sc = w, s2
        if it % 1000 == 999: step *= 0.6
    if best is None or sc > best:
        best, bestv = sc, v
    print("restart", restart, "score", round(sc, 5), "best", round(best, 5), flush=True)
    if best > 0.05: break
print("BEST", best)
print("V", bestv)
