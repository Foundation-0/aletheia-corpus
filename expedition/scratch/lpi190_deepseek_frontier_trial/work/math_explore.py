from fractions import Fraction as F
import math

def st(j): return F(math.comb(2*j,j), j+1)
def cm(j): return F(1) if j==0 else F(math.comb(2*j,j),2)

def power_poly(p, r):
    out = {0: F(1)}
    for _ in range(r):
        new = {}
        for a, ca in out.items():
            for b, cb in p.items():
                new[a+b] = new.get(a+b, F(0)) + ca*cb
        out = new
    return out

for name, E in [('ST', st), ('CM', cm)]:
    for k, poly in [(3, {3: F(1), 1: F(-2)}), (4, {4: F(1), 2: F(-3), 0: F(1)})]:
        mom = []
        for r in range(1, 5):
            pp = power_poly(poly, r)
            val = sum(c*E(e) for e, c in pp.items() if e % 2 == 0)
            mom.append(val)
        print(name, 'Sym^', k, [str(x) for x in mom])

# B_k values just check
def B(k, a, p):
    if k == 0: return 1
    if k == 1: return a
    h0, h1 = 1, a
    for _ in range(2, k+1):
        h0, h1 = h1, a*h1 - p*h0
    return h1

print('B3', B(3, 3, 2), 27-12, 'B4', B(4, 3, 2), 81-54+4)

# Extremal 3-atom supports: support at -1, 3, c. Build linear system for weights.
def solve_linear(M, b):
    # rational Gaussian elimination
    n = len(M)
    A = [[F(M[i][j]) for j in range(n)] + [F(b[i])] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x/pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [A[r][k]-f*A[col][k] for k in range(n+1)]
    return [A[i][n] for i in range(n)]

def three_atom(m1, m2, m3, c):
    # points -1, 3, c
    pts = [F(-1), F(3), F(c)]
    M = [[F(1) for _ in pts], pts, [x*x for x in pts]]
    w = solve_linear(M, [F(1), m1, m2])
    m3v = sum(w[i]*pts[i]**3 for i in range(3))
    m4v = sum(w[i]*pts[i]**4 for i in range(3))
    return w, m3v, m4v

print('nonCM upper c=1/2:', three_atom(0,1,1,F(1,2)))
print('CM upper c=1:', three_atom(0,2,3,1))

# two-atom lower endpoint: mean 0, points -p, q, weights q/(p+q), p/(p+q); m2=pq, m3=pq(q-p)
# nonCM: pq=1, q-p=1 => m4 = pq(q^2 - pq + p^2) = (q-p)^2 + pq = 2
# CM: pq=2, q-p=3/2 => m4 = 2((3/2)^2 + 2)=17/2
print('nonCM lower m4', 1*((F(1))**2 + 1))
print('CM lower m4', 2*((F(3,2))**2 + 2))

# rational atomic 3-point measures with (m1,m2,m3) fixed and near lower endpoint?
# Try find rational 3-atom examples to demonstrate density; search over small rational support?
# Let's just find any rational 3-atom with (0,1,1) and various m4.
def generic_atomic_m4(pts):
    pts = [F(p) for p in pts]
    M = [[F(1) for _ in pts], pts, [x*x for x in pts]]
    w = solve_linear(M, [F(1), F(0), F(1)])
    m3 = sum(w[i]*pts[i]**3 for i in range(3))
    m4 = sum(w[i]*pts[i]**4 for i in range(3))
    return w, m3, m4

for pts in [(-1,2,3),(-1,1,2),(-1,0,3),(F(-1,2),F(1,2),F(3,2))]:
    print('pts', pts, generic_atomic_m4(pts))

# search rational triples in {-1,0,1,2,3,...} with m3=1 exactly
found=[]
from itertools import combinations
grid=[F(n,2) for n in range(-2,7)]
for a,b,c in combinations(grid,3):
    w,m3,m4=generic_atomic_m4((a,b,c))
    if m3==1 and all(x>=0 for x in w):
        found.append(((a,b,c),w,m4))
found.sort(key=lambda t:t[2])
print('rational 3-atom with m3=1: min m4', found[:5], 'max', found[-3:])

# symmetric impostors with (m1,m2)=(0,1): unnormalized symmetric 2-atom at -1,1? mean 0 m2=1 -> atoms -1,1 weights 1/2
print('symmetric 2-atom (-1,1) weights 1/2 moments', 0,1,0,1)
