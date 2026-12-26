#!/usr/bin/env python3
# R2 Attack 2+4: (A) third-regime RigiditySemiring Gamma_3 axiom check;
# (B) p=5 UnitSlopeMap with NON-LINEAR Hensel digit map + lifting brute force.
# Exact int arithmetic only. No floats. No bare `assert` (explicit check/raise).
import sys
from itertools import product

FAILS = []
def check(name, cond, detail=""):
    if cond:
        print(f"PASS {name}")
    else:
        print(f"FAIL {name} :: {detail}")
        FAILS.append((name, detail))

# ============================================================
# (A) Gamma_3 = {(0,-inf)} ∪ (N_{>=1} x Z), lex order (a first, then k)
#     ⊕ = (+, max), ⊙ = (·, +)   [leading-term Laurent semiring N[t,t^-1]/absorption]
# ============================================================
# element: None = 0_Gamma, else (a,k) with a>=1, k int (k=-10**18 stands for -inf only on zero)
NEGINF = None  # zero element marker

def gadd(x, y):
    if x is None: return y
    if y is None: return x
    return (x[0] + y[0], max(x[1], y[1]))

def gmul(x, y):
    if x is None or y is None: return None
    return (x[0] * y[0], x[1] + y[1])

def gleq(x, y):
    if x is None: return True
    if y is None: return False
    return (x[0] < y[0]) or (x[0] == y[0] and x[1] <= y[1])

G0, G1 = None, (1, 0)
W = [None] + [(a, k) for a in range(1, 6) for k in range(-3, 4)]

# closure
ok = all((gadd(x, y) is None) or (gadd(x, y)[0] >= 1) for x in W for y in W) and \
     all((gmul(x, y) is None) or (gmul(x, y)[0] >= 1) for x in W for y in W)
check("G3 closure", ok)

# associativity / commutativity
ok = all(gadd(gadd(x, y), z) == gadd(x, gadd(y, z)) for x in W for y in W for z in W)
check("G3 add_assoc", ok)
ok = all(gmul(gmul(x, y), z) == gmul(x, gmul(y, z)) for x in W for y in W for z in W)
check("G3 mul_assoc", ok)
ok = all(gadd(x, y) == gadd(y, x) and gmul(x, y) == gmul(y, x) for x in W for y in W)
check("G3 commutative", ok)

# distributivity
ok = all(gmul(x, gadd(y, z)) == gadd(gmul(x, y), gmul(x, z)) for x in W for y in W for z in W)
check("G3 distributivity", ok)

# identities
ok = all(gadd(x, G0) == x and gadd(G0, x) == x for x in W) and \
     all(gmul(x, G1) == x and gmul(G1, x) == x for x in W) and \
     all(gmul(x, G0) is None and gmul(G0, x) is None for x in W)
check("G3 identities (0,1,annihilation)", ok)

# total order + antisymmetry + positivity + 0<1
ok = all(gleq(x, y) or gleq(y, x) for x in W for y in W)
check("G3 total order", ok)
ok = all(not (gleq(x, y) and gleq(y, x)) or x == y for x in W for y in W)
check("G3 antisymmetry", ok)
ok = all(gleq(G0, x) for x in W)
check("G3 positivity 0<=x", ok)
check("G3 0<1", gleq(G0, G1) and not gleq(G1, G0))

# monotonicity of both ops (both arguments)
ok = all(gleq(gadd(x, z), gadd(y, z)) and gleq(gadd(z, x), gadd(z, y))
         for x in W for y in W for z in W if gleq(x, y))
check("G3 add monotone", ok)
ok = all(gleq(gmul(x, z), gmul(y, z)) and gleq(gmul(z, x), gmul(z, y))
         for x in W for y in W for z in W if gleq(x, y))
check("G3 mul monotone", ok)

# multiplicative cancellation for c > 0
bad = [(x, y, c) for x in W for y in W for c in W
       if c is not None and gmul(x, c) == gmul(y, c) and x != y]
check("G3 mult cancellation", not bad, str(bad[:3]))

# additive cancellation FAILS (third regime!)
coll = (gadd((1, 0), (1, 5)) == gadd((1, 3), (1, 5))) and ((1, 0) != (1, 3))
check("G3 additive collision exists (NOT add-cancellative)", coll)

# non-idempotent: 1 < 1+1
check("G3 non-idempotent 1<1+1", gleq(G1, gadd(G1, G1)) and gadd(G1, G1) != G1)

# sharp dominance FAILS in G3: |y|<|x| but x+y != x
sd_fail = gleq((1, 0), (1, 5)) and gadd((1, 5), (1, 0)) != (1, 5)
check("G3 sharp dominance FAILS", sd_fail)

# zero-sum-free holds
ok = all(not (gadd(x, y) is None) or (x is None and y is None) for x in W for y in W)
check("G3 zero-sum-free", ok)

# a < a+a for all a>0
ok = all(gadd(a, a) != a and gleq(a, gadd(a, a)) for a in W if a is not None)
check("G3 a<a+a for a>0", ok)

# natural order FAILS: (1,5) <= (2,0) but no z with (1,5)+z = (2,0)
wide = [None] + [(a, k) for a in range(1, 8) for k in range(-6, 7)]
no_z = not any(gadd((1, 5), z) == (2, 0) for z in wide)
check("G3 natural order FAILS ((1,5)<= (2,0) not algebraic)", gleq((1, 5), (2, 0)) and no_z)

print()
# ============================================================
# (B) p=5 UnitSlopeMap H with NON-LINEAR digit map.
#     sigma'(r): 0,1,2 -> r ; 3->4 ; 4->3   (swap 3,4)
#     psi(5q+r) = 5q + sigma'(r)
#     H(5q+r)   = 5*psi(q) + r
# ============================================================
P = 5
def sigma(r):
    r = r % P
    if r == 3: return 4
    if r == 4: return 3
    return r

def psi(x):
    q, r = divmod(x, P)   # floor division, r in 0..4, works for negatives
    return P * q + sigma(r)

def H(x):
    q, r = divmod(x, P)
    return P * psi(q) + r

def v_p(n, p):
    n = abs(n)
    if n == 0:
        return 10**9  # +infinity sentinel
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c

# unit-secant property on a wide range + targeted high-valuation pairs
bad = []
for x in range(-300, 301):
    for y in range(-300, 301):
        if x == y: continue
        if v_p(H(x) - H(y), P) != v_p(x - y, P):
            bad.append((x, y))
            if len(bad) > 5: break
    if len(bad) > 5: break
check("H(p=5) unit-secant on [-300,300]^2", not bad, str(bad[:5]))

bad = []
for k in range(1, 8):
    for m in range(1, 7):
        for (x, y) in [(P**k * m, 0), (P**k * m, P**k), (P**k * m + 1, 1), (-P**k * m, P**k)]:
            if x == y: continue
            if v_p(H(x) - H(y), P) != v_p(x - y, P):
                bad.append((x, y))
check("H(p=5) unit-secant targeted high-valuation pairs", not bad, str(bad[:5]))

# digit maps at various (z,k): bijection fixing 0? linear?
print("digit maps (z,k) -> u_t mod 5, bijection?, linear?")
for z in [0, 1, 2, 5, 7, 25]:
    for k in [0, 1, 2, 3]:
        step = P**k
        us = []
        for t in range(P):
            if t == 0:
                us.append(0)
            else:
                d = H(z + step * t) - H(z)
                assert d % step == 0
                us.append((d // step) % P)
        bij = sorted(us) == list(range(P))
        lin = any(all(us[t] == (c * t) % P for t in range(P)) for c in range(1, P))
        print(f"  z={z} k={k}: u={us} bijection={bij} linear={lin}")
        check(f"H digit map bijection z={z} k={k}", bij, str(us))

# the key non-linearity witness at (z=0,k=1)
z, k = 0, 1
step = P**k
us = [0] + [((H(z + step * t) - H(z)) // step) % P for t in range(1, P)]
check("H digit map at (0,1) is NON-LINEAR", us == [0, 1, 2, 4, 3] and
      not any(all(us[t] == (c * t) % P for t in range(P)) for c in range(1, P)), str(us))

# Hensel lifting brute force: for each depth k, each target Y mod 5^k has EXACTLY ONE z mod 5^k
for k in range(1, 5):
    mod = P**k
    Hz = [H(z) % mod for z in range(mod)]
    counts = {}
    for z in range(mod):
        counts[Hz[z]] = counts.get(Hz[z], 0) + 1
    ok = all(counts.get(Y, 0) == 1 for Y in range(mod)) and len(counts) == mod
    check(f"H Hensel: unique lift for every target mod 5^{k}", ok,
          f"distinct targets hit: {len(counts)}/{mod}")

# linear closed-form FAILS at (z=0,k=1): target Y=15 (mod 25). correct digit t*=4; no c works for all targets
z, k = 0, 1
mod = P**(k + 1)
step = P**k
fails_for_all_c = True
for c in range(1, P):
    # linear rule: t = (c^{-1} * s) mod p where target Y = H(z) + step*s
    cinv = pow(c, -1, P)
    ok_c = True
    for s in range(P):
        Y = (H(z) + step * s) % mod
        t_lin = (cinv * s) % P
        if (H(z + step * t_lin) - H(z)) % mod != (Y - H(z)) % mod:
            ok_c = False
            break
    if ok_c:
        fails_for_all_c = False
check("H: NO linear digit rule c works at (z=0,k=1)", fails_for_all_c)

# correct (non-linear) digit rule works: t = sigma^{-1}(s)
ok = True
for s in range(P):
    Y = (H(0) + P * s) % (P * P)
    t_star = {0: 0, 1: 1, 2: 2, 4: 3, 3: 4}[s]  # sigma inverse
    if (H(P * t_star) - H(0)) % (P * P) != (Y - H(0)) % (P * P):
        ok = False
check("H: non-linear digit rule sigma^-1 solves every target at (0,1)", ok)

print()
if FAILS:
    print(f"=== {len(FAILS)} FAILURES ===")
    for n, d in FAILS:
        print(" ", n, d)
    sys.exit(1)
print("=== ALL CHECKS PASSED ===")
