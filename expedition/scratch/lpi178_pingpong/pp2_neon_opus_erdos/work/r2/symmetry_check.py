"""Check the symmetry facts R1's kernel checker (scratch_r1/bench_k8.lean) silently relies on, for C_{28,7}:
(i) layer swap (x,0)->(x+t,1), (y,1)->(y+t+s1,0) maps colour c -> c + 2t + s1 (automorphism up to colour shift);
(ii) units u = 1 mod 4 fix s1=7 and act as colour-multiplier automorphisms;
(iii) orbit minima of Z_28\\{0} under those units are exactly {1,2,3,4,7,14,21}.  No floats, no bare assert."""
import sys
m, s1 = 28, 7
FAIL = []
def col(u, v):
    if u == 2*m or v == 2*m:
        w = v if u == 2*m else u
        return (2*w) % m if w < m else (2*(w-m)+s1) % m
    if u < m and v < m: return (u+v) % m
    if u >= m and v >= m: return (u+v-2*m+s1) % m
    return (u+v) % m
N = 2*m+1
for t in range(m):
    def sw(x):
        if x == 2*m: return x
        return m + (x+t) % m if x < m else (x-m+t+s1) % m
    for u in range(N):
        for v in range(u+1, N):
            if col(sw(u), sw(v)) != (col(u, v) + 2*t + s1) % m: FAIL.append(("swap", t, u, v))
units = [u for u in range(1, m) if u % 4 == 1 and all((u*k) % m != 1 or True for k in [0]) and __import__('math').gcd(u, m) == 1]
for u in units:
    if (u*s1) % m != s1: FAIL.append(("unit fixes s1", u))
    def mu(x):
        if x == 2*m: return x
        return (u*x) % m if x < m else m + (u*(x-m)) % m
    for a in range(N):
        for b in range(a+1, N):
            if col(mu(a), mu(b)) != (u*col(a, b)) % m: FAIL.append(("unit", u, a, b))
mins = sorted({min((u*d) % m for u in units) for d in range(1, m)})
print("units:", units, " orbit minima:", mins)
if mins != [1, 2, 3, 4, 7, 14, 21]: FAIL.append(("orbits", mins))
print("FAILURES:", FAIL[:5] if FAIL else "none")
sys.exit(1 if FAIL else 0)
