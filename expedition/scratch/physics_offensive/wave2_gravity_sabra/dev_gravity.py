#!/usr/bin/env python3
"""Dev cross-checks for the AeST inertia study. Exact Q only."""
from fractions import Fraction as Q
from itertools import permutations, product

# ---- exact multivariate polynomials over Q in (r, B, lam): monomial dict ----
def pmul(a, b):
    out = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = tuple(x + y for x, y in zip(m1, m2))
            out[m] = out.get(m, Q(0)) + c1 * c2
    return {m: c for m, c in out.items() if c != 0}

def padd(a, b):
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, Q(0)) + c
    return {m: c for m, c in out.items() if c != 0}

def pneg(a):
    return {m: -c for m, c in a.items()}

def psub(a, b):
    return padd(a, pneg(b))

def pscale(a, c):
    return {m: c * v for m, v in a.items()} if c != 0 else {}

def pconst(c):
    return {(0, 0, 0): Q(c)} if c != 0 else {}

def pvar(i):
    m = [0, 0, 0]
    m[i] = 1
    return {tuple(m): Q(1)}

def peval(p, r, B, lam):
    vals = (r, B, lam)
    tot = Q(0)
    for m, c in p.items():
        t = c
        for e, v in zip(m, vals):
            t *= v ** e
        tot += t
    return tot

r, B, lam = pvar(0), pvar(1), pvar(2)
b = psub(pconst(2), B)
d = padd(pconst(2), pmul(B, lam))
S = psub(pmul(pmul(b, r), lam), pscale(padd(pconst(1), lam), 4))
T = padd(pmul(r, d), pscale(padd(pconst(1), lam), 4))

# M = 8 B r H, polynomial entries
M = [[pmul(pmul(pconst(16), pmul(r, r)), pmul(b, d)),
      pneg(pmul(pmul(pconst(8), r), b)),
      pneg(pmul(pmul(pconst(8), r), b))],
     [pneg(pmul(pmul(pconst(8), r), b)),
      padd(pmul(B, r), pconst(4)),
      pconst(4)],
     [pneg(pmul(pmul(pconst(8), r), b)),
      pconst(4),
      psub(pconst(4), pscale(B, 2))]]

def pdet3(a):
    tot = {}
    for p in permutations(range(3)):
        term = pconst(1)
        for i, j in enumerate(p):
            term = pmul(term, a[i][j])
        inv = sum(1 for i in range(3) for j in range(i + 1, 3) if p[i] > p[j])
        tot = padd(tot, pneg(term) if inv % 2 else term)
    return tot

detM = pdet3(M)
target = pmul(pmul(pmul(pconst(32), pmul(B, B)), pmul(r, r)), pmul(b, S))
print("det M == 32 B^2 r^2 b S :", detM == target)

# leading 2x2 minor of M
min2 = psub(pmul(M[0][0], M[1][1]), pmul(M[0][1], M[1][0]))
target2 = pmul(pmul(pconst(16), pmul(r, r)), pmul(b, pmul(B, T)))
print("minor2 M == 16 r^2 b B T :", min2 == target2)

# ---- rational helpers ----
def mat(rows):
    return [[Q(x) for x in row] for row in rows]

def det(A):
    n = len(A)
    tot = Q(0)
    for p in permutations(range(n)):
        term = Q(1)
        for i, j in enumerate(p):
            term *= A[i][j]
        inv = sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j])
        tot += -term if inv % 2 else term
    return tot

def hessian(rr, BB, ll):
    bb = 2 - BB
    dd = 2 + BB * ll
    v = Q(1, 2) / (BB * rr)
    return mat([[2 * rr * bb * dd / BB, -bb / BB, -bb / BB],
                [-bb / BB, Q(1, 8) + v, v],
                [-bb / BB, v, v - Q(1, 4) / rr]])

def inertia(A):
    Mx = [list(row) for row in A]
    n = len(Mx)
    pos = neg = zer = 0
    i = 0
    while i < n:
        if Mx[i][i] != 0:
            p = Mx[i][i]
            pos += p > 0
            neg += p < 0
            for k in range(i + 1, n):
                if Mx[k][i] != 0:
                    f = Mx[k][i] / p
                    for j in range(i, n):
                        Mx[k][j] -= f * Mx[i][j]
            i += 1
            continue
        j = next((k for k in range(i + 1, n) if Mx[k][k] != 0), None)
        if j is not None:
            Mx[i], Mx[j] = Mx[j], Mx[i]
            for row in Mx:
                row[i], row[j] = row[j], row[i]
            continue
        k = next((t for t in range(i + 1, n) if Mx[t][i] != 0), None)
        if k is None:
            zer += n - i
            break
        a, c = Mx[k][i], Mx[k][k]
        pos += 1
        neg += 1
        for t in range(i + 2, n):
            if Mx[t][i] != 0 or Mx[t][k] != 0:
                x = (c * Mx[t][i] - a * Mx[t][k]) / (-a * a)
                y = (a * Mx[t][i]) / (-a * a)
                for s in range(i, n):
                    Mx[t][s] -= x * Mx[i][s] + y * Mx[k][s]
        i += 2
    return pos, neg, zer

def trace(A):
    return sum((A[i][i] for i in range(len(A))), Q(0))

def frob2(A):
    return sum((A[i][j] ** 2 for i in range(len(A)) for j in range(len(A))), Q(0))

# ---- 96-point grid: slack minimum ----
grid_r = [Q(1, 2), Q(1), Q(2), Q(5), Q(7), Q(8), Q(9), Q(16)]
grid_B = [Q(1, 2), Q(1), Q(3, 2)]
grid_l = [Q(-1, 2), Q(0), Q(1), Q(2)]
best = None
counts = {}
for rr, BB, ll in product(grid_r, grid_B, grid_l):
    H = hessian(rr, BB, ll)
    n = inertia(H)
    counts[n] = counts.get(n, 0) + 1
    tr, tr2 = trace(H), frob2(H)
    slack = Q(n[0]) - tr * tr / tr2
    if best is None or slack < best[0]:
        best = (slack, (rr, BB, ll), n, tr, tr2)
print("inertia census:", counts)
print("min slack:", best[0], "at (r,B,lam) =", best[1], "inertia", best[2])
print("  tr =", best[3], " trH2 =", best[4])

# ---- equality-defect identity: (H^2 - c H)_{01} with c = tr/2 ----
# (H^2)_{01} = H01*(H00 + H11 + v); defect = (-b/B)*(H00 + 1/8 + 2v + 1/(4r))
rr, BB, ll = Q(7), Q(1), Q(1)
H = hessian(rr, BB, ll)
c = trace(H) / 2
H2 = [[sum(H[i][k] * H[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
bb = 2 - BB
v = Q(1, 2) / (BB * rr)
defect = (-bb / (2 * BB)) * (H[0][0] + Q(1, 8) + 2 * v + Q(1, 4) / rr)
print("(H^2-cH)_01 == defect:", H2[0][1] - c * H[0][1] == defect, " defect =", defect)

# ---- slack -> 0 sequence B=1/m, r=1/m^2, lam=1 ----
for m in (10, 100, 1000):
    H = hessian(Q(1, m * m), Q(1, m), Q(1))
    n = inertia(H)
    tr, tr2 = trace(H), frob2(H)
    print(f"m={m}: inertia={n} slack={n[0] - tr*tr/tr2}")

# ---- caustic eigenvalue gap at S=0: (tr)^2 - 4 m2 ----
def m2sum(H):
    return (det([row[:2] for row in H[:2]])
            + H[0][0] * H[2][2] - H[0][2] ** 2
            + H[1][1] * H[2][2] - H[1][2] ** 2)

for BB, ll in [(Q(1), Q(1)), (Q(1, 2), Q(2)), (Q(3, 2), Q(1, 3))]:
    bb = 2 - BB
    rstar = 4 * (1 + ll) / (bb * ll)
    H = hessian(rstar, BB, ll)
    gap = trace(H) ** 2 - 4 * m2sum(H)
    print(f"caustic B={BB} lam={ll}: r*={rstar} det={det(H)} gap=(a-b)^2={gap} >0: {gap > 0}")

# ---- (p,P) witness ----
H = hessian(Q(1, 2), Q(1, 2), Q(-1, 2))
pp = [row[1:] for row in H[1:]]
bb, dd = Q(3, 2), Q(7, 4)
print("witness det_pp:", det(pp), " c_s2:", bb * dd / (4 * Q(1, 2)), " inertia_pp:", inertia(pp),
      " full:", inertia(H))
print("det_pp formula:", (bb * Q(1, 2) - 4) / (32 * Q(1, 2) * Q(1, 4)))

# ---- negative controls ----
H = hessian(Q(1), Q(1), Q(-3))
print("lam=-3 control: Delta1=", H[0][0], " Delta2=", det([row[:2] for row in H[:2]]),
      " S=", (2 - Q(1)) * 1 * (-3) - 4 * (1 - 3), " inertia=", inertia(H))
H = hessian(Q(3), Q(2), Q(1))
print("B=2 edge: D1,D2,D3 =", H[0][0], det([row[:2] for row in H[:2]]), det(H))
H = hessian(Q(3), Q(3), Q(1))
print("B=3 ghost: D1 =", H[0][0], " inertia=", inertia(H))

# ---- tr H decomposition ----
rr, BB, ll = Q(1, 3), Q(3, 2), Q(-1, 2)
H = hessian(rr, BB, ll)
bb, dd = 2 - BB, 2 + BB * ll
print("trH == 2rbd/B + 1/8 + (4-B)/(4Br):",
      trace(H) == 2 * rr * bb * dd / BB + Q(1, 8) + (4 - BB) / (4 * BB * rr))

# ---- scordatura exponent ----
# k_J^4 = C a^4 rho(a)/rho0, rho ~ a^-3 -> k_J^4 ~ a ; ratio^4 = 1/(1+z)
for z in (Q(0), Q(1, 2), Q(1100)):
    a = 1 / (1 + z)
    print(f"z={z}: (kJ ratio)^4 = {a}  (=1/(1+z): {a == 1/(1+z)})")
# binding caustic k*(z) ~ (1+z)^-1 vs scordatura (1+z)^-1/4: ratio^4 ~ (1+z)^-3
print("exponent separation: binding -1 vs scordatura -1/4; ratio^4 exponent -3")

# ---- two-stream closure witness ----
# single stream (w=1,u=1) vs two streams (1/2,0),(1/2,2): same (rho,j)=(1,1), m2 1 vs 2
print("two-stream m2 defect:", Q(1, 2) * 0 + Q(1, 2) * 4 - 1)
# crossing particles q1=0,u1=1; q2=1,u2=0 meet at t=1: rho=2,j=1,m2=1 vs single-stream m2=1/2
print("post-caustic m2 defect:", 1 - Q(2) * (Q(1, 2) ** 2))
