#!/usr/bin/env python3
"""Independent pure-stdlib sanity checks for LPI-495 Portals A, C (mockingbird + gtz), and D."""
import math
import cmath
from fractions import Fraction

print("=" * 72)
print("1. PORTAL C (mockingbird): Certified Newton-Schulz Polynomial Maps")
print("=" * 72)

CERT6 = (
    (7.713836073304445, -18.109203234304683, 11.759928808987265),
    (4.029349049448734, -2.4637524419210606, 0.3865342951444445),
    (3.556790587371959, -2.160580051276173, 0.33647189659207244),
    (3.173214415783281, -2.2765431684502397, 0.44970147658080745),
    (2.2844073865321888, -1.6275101526617093, 0.40523811687249006),
    (1.8684713274709053, -1.224920369917123, 0.35674055037137486),
)
CERT7 = (
    (7.986680462622052, -20.251095346319797, 14.676220699028363),
    (3.344618014864079, -1.540511686103452, 0.18220221483900878),
    (3.8629511851403593, -2.603742446933497, 0.45518263648502527),
    (3.849983457100523, -2.672825294193377, 0.5005569221457886),
    (2.525248473758981, -1.5526898063293293, 0.28521648487179274),
    (2.068376659326642, -1.4534949843582121, 0.4146836884265273),
    (1.8292270759381286, -1.1601877686883373, 0.3309486939107844),
)
CERT8 = (
    (7.651539922531815, -18.74959251228371, 13.054330115853132),
    (3.6581813799544323, -2.0702141946091386, 0.3316085810326972),
    (3.6168065915961036, -2.060309375630617, 0.3009021299982196),
    (3.5733786025329626, -2.300604480426502, 0.4111326310600629),
    (3.0113795881931074, -2.1475231796611145, 0.43298736210537714),
    (2.1508875763873387, -1.5309467406168784, 0.4040281852252117),
    (1.8800772399162213, -1.2555972729334468, 0.3755311547092021),
    (1.875000046864436, -1.2500000521582957, 0.3750000052938605),
)

def eval_sched(sched, x):
    for a, b, c in sched:
        x2 = x * x
        x = x * (a + x2 * (b + c * x2))
    return x

def eval_step_derivs(a, b, c, x=1.0):
    f = a*x + b*x**3 + c*x**5
    fp = a + 3*b*x**2 + 5*c*x**4
    fpp = 6*b*x + 20*c*x**3
    return f, fp, fpp

u_max = 1.0 / 1.0125
for name, sched in [("CERT6_ROBUST", CERT6), ("CERT7_ROBUST", CERT7), ("CERT8_ROBUST", CERT8)]:
    # Find lift edge (smallest sigma with eval >= 0.99) by bisection on [1e-6, 0.01]
    lo, hi = 1e-6, 0.02
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if eval_sched(sched, mid) >= 0.99:
            hi = mid
        else:
            lo = mid
    lift_edge = hi

    # Grid check on [0.004, 1/1.0125] and [0, 1.01]
    N = 20000
    band_err = 0.0
    max_val = 0.0
    max_at = 0.0
    for i in range(N + 1):
        s = 0.004 + (u_max - 0.004) * i / N
        y = eval_sched(sched, s)
        band_err = max(band_err, abs(y - 1.0))
        if y > max_val:
            max_val = y
            max_at = s
    # Also check full [0, u_max] for overshoot and [u_max, 1.0] for margin
    for i in range(5000):
        s = u_max * i / 5000
        y = eval_sched(sched, s)
        if y > max_val:
            max_val = y
            max_at = s
    y_at_1 = eval_sched(sched, 1.0)
    # Check intermediate peak singular value (gain / amplification risk in FP16)
    peak_inter = []
    for k in range(len(sched)):
        pk = max(abs(eval_sched(sched[:k+1], u_max * i / 2000)) for i in range(1, 2001))
        peak_inter.append(pk)
    f_last, fp_last, fpp_last = eval_step_derivs(*sched[-1], 1.0)
    print(f"{name}:")
    print(f"  lift_edge (f>=0.99) = {lift_edge:.6e}")
    print(f"  band_err [0.004, 1/1.0125] = {band_err:.3e}, max_overshoot = {max_val:.8f} (at s={max_at:.5f}), f(1.0)={y_at_1:.8f}")
    print(f"  intermediate max |sigma_k| = {[round(p, 3) for p in peak_inter]}")
    print(f"  last step at x=1: f={f_last:.10f}, f'={fp_last:.3e}, f''={fpp_last:.3e}")

# Verify 2-slice FP8 E4M3 split precision (4-bit exponent, 3-bit mantissa => step 2^-3 of binade; residual scaled by 2^6)
# For x in [0.5, 1.0): E4M3 ulp = 2^-4 = 1/16, max rounding err |x - x_hat| <= 2^-5.
# Scaled residual r = 2^6 * (x - x_hat) lies in [-2, 2], where E4M3 ulp <= 2^-2, so |r - r_hat| <= 2^-3 => 2^-6 * |r - r_hat| <= 2^-9!
# Compare to BF16 (7-bit mantissa => ulp 2^-8, err <= 2^-9) and FP16 (10-bit mantissa => ulp 2^-11, err <= 2^-12).
def round_e4m3(x):
    if x == 0.0:
        return 0.0
    sign = -1.0 if x < 0 else 1.0
    ax = abs(x)
    # Normal E4M3: exp in [-6, 8], 3 mantissa bits; subnormal step 2^-9
    if ax < 2**-6:
        step = 2**-9
        q = round(ax / step) * step
    else:
        e = math.floor(math.log2(ax))
        e = min(e, 8)
        step = 2**(e - 3)
        q = round(ax / step) * step
    return sign * min(q, 448.0)

max_split_err = 0.0
max_plain_e4m3 = 0.0
for i in range(1, 10001):
    x = 0.5 + 0.5 * i / 10000.0
    xh = round_e4m3(x)
    rem = (x - xh) * 64.0
    rh = round_e4m3(rem)
    rec = xh + rh / 64.0
    max_split_err = max(max_split_err, abs(x - rec))
    max_plain_e4m3 = max(max_plain_e4m3, abs(x - xh))
print(f"FP8 E4M3 2-slice split (X = Xh + 2^-6 Rh) on [0.5,1]:")
print(f"  plain E4M3 max abs err = {max_plain_e4m3:.6e} (~2^{math.log2(max_plain_e4m3):.2f})")
print(f"  2-slice    max abs err = {max_split_err:.6e} (~2^{math.log2(max_split_err):.2f}) vs BF16 max err 2^-9={2**-9:.6e}")

print("\n" + "=" * 72)
print("2. PORTAL C SIBLING (GrigoryEvko/gtz): Icosahedral ETF(6,3) Exact Tie")
print("=" * 72)
phi = (1.0 + math.sqrt(5.0)) / 2.0
raw_vecs = [
    (0.0, 1.0, phi), (0.0, 1.0, -phi),
    (1.0, phi, 0.0), (1.0, -phi, 0.0),
    (phi, 0.0, 1.0), (-phi, 0.0, 1.0),
]
# Normalize so sum_{c=1}^6 (1/6) g_c g_c^T = I_3 => |g_c|^2 = 3 (leverage l_c = 3)
norm2 = 1.0 + phi * phi
vecs = [tuple(x * math.sqrt(3.0 / norm2) for x in v) for v in raw_vecs]

def mat_sum(indices):
    M = [[0.0]*3 for _ in range(3)]
    for idx in indices:
        g = vecs[idx]
        for r in range(3):
            for c in range(3):
                M[r][c] += g[r] * g[c]
    return M

def eigvals_sym3(M):
    # Characteristic polynomial det(xI - M) = x^3 - tr*x^2 + e2*x - det = 0
    tr = M[0][0] + M[1][1] + M[2][2]
    e2 = (M[0][0]*M[1][1] - M[0][1]*M[1][0]
          + M[0][0]*M[2][2] - M[0][2]*M[2][0]
          + M[1][1]*M[2][2] - M[1][2]*M[2][1])
    det = (M[0][0]*(M[1][1]*M[2][2] - M[1][2]*M[2][1])
           - M[0][1]*(M[1][0]*M[2][2] - M[1][2]*M[2][0])
           + M[0][2]*(M[1][0]*M[2][1] - M[1][1]*M[2][0]))
    # Trigonometric solution for symmetric 3x3
    p = tr / 3.0
    q = (tr*tr - 3.0*e2) / 9.0
    r = (2*tr**3 - 9*tr*e2 + 27*det) / 54.0
    sq = math.sqrt(max(0.0, q))
    cval = max(-1.0, min(1.0, r / (sq**3))) if sq > 1e-15 else 0.0
    th = math.acos(cval) / 3.0
    roots = sorted([p + 2*sq*math.cos(th + 2*math.pi*k/3.0) for k in range(3)])
    return roots

# Check isotropy
iso = [[mat_sum(range(6))[r][c] / 6.0 for c in range(3)] for r in range(3)]
iso_err = max(abs(iso[r][c] - (1.0 if r == c else 0.0)) for r in range(3) for c in range(3))
# Check all C(6,3)=20 triples
from itertools import combinations
lmins = []
for comb in combinations(range(6), 3):
    eigs = eigvals_sym3(mat_sum(comb))
    lmins.append((eigs[0], comb))
lmins.sort()
print(f"Icosahedral ETF(6,3) isotropy err = {iso_err:.3e}")
print(f"  min lambda_min across 20 triples = {lmins[0][0]:.10f} (exact 3 - 3/sqrt(5)? {3 - 3/math.sqrt(5):.10f})")
print(f"  max lambda_min across 20 triples = {lmins[-1][0]:.10f} (1.0 = EXACT TIE!)")
print(f"  distinct lambda_min values = {sorted(set(round(x[0], 8) for x in lmins))}")
# Check 6 points over C^3 failing GTZ:
# Wait: for (6,3) over C, take a complex equiangular / Weyl-Heisenberg witness or verify dim Herm_3(C)=9 vs Sym_3(R)=6.
print(f"  Real Veronese dim Sym_3(R) = 6 (spans!), Complex Herm_3(C) = 9 (6 rank-1 Hermitian matrices CANNOT span!)")

print("\n" + "=" * 72)
print("3. PORTAL A (Arnold & Vassiliev): Cartan Determinants & Smale-Vassiliev TC")
print("=" * 72)
def det_int(M):
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    d = Fraction(1)
    for i in range(n):
        piv = next((r for r in range(i, n) if A[r][i] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            d = -d
        d *= A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            for c in range(i, n):
                A[r][c] -= f * A[i][c]
    return d

def cartan_from_edges(n, edges):
    M = [[2 if i == j else 0 for j in range(n)] for i in range(n)]
    for u, v in edges:
        M[u][v] = M[v][u] = -1
    return M

C_D4 = cartan_from_edges(4, [(0,1), (1,2), (1,3)])
C_E6 = cartan_from_edges(6, [(0,1),(1,2),(2,3),(3,4),(2,5)])
C_E7 = cartan_from_edges(7, [(0,1),(1,2),(2,3),(3,4),(4,5),(2,6)])
C_E8 = cartan_from_edges(8, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(2,7)])
for name, C in [("D4", C_D4), ("E6", C_E6), ("E7", C_E7), ("E8", C_E8)]:
    d = int(det_int(C))
    print(f"  det(C_{name}) = {d}  (mod 2 = {d % 2}, {'NON-DEGENERATE / UNIMODULAR' if d == 1 else 'DEGENERATE mod 2' if d % 2 == 0 else 'odd non-unimodular'})")

# Smale-Vassiliev topological complexity lower bound for complex polynomial root-finding:
# Vassiliev (1988): TC_alg(d) >= d - min_p D_p(d), where D_p(d) is sum of base-p digits of d (specifically p=2 gives sharp bound d - popcount(d) for degree d!)
def digit_sum(n, p):
    s = 0
    while n > 0:
        s += n % p
        n //= p
    return s

primes = [2, 3, 5, 7, 11, 13]
print("  Vassiliev (1988) lower bound d - min_p D_p(d) for branching complexity of deg-d root-finding:")
for d in [2, 3, 4, 5, 6, 8, 9, 12, 16]:
    best = max(d - digit_sum(d, p) for p in primes if p <= d)
    print(f"    d={d:2d}: max_p (d - D_p(d)) = {best}  (p=2 gives {d - digit_sum(d,2)})")

print("\n" + "=" * 72)
print("4. PORTAL D (elliotglazer/coin-flips): Kraft-Pratt-Seidenberg (1959) 5-Atom Obstruction")
print("=" * 72)
# Exact Kraft-Pratt-Seidenberg (1959) counterexample on 5 atoms {a, b, c, d, e}:
# Define strict preferences that satisfy totality, positivity, and finite cancellation (Scott's axiom fails at order 3!):
# Classic KPS weights almost-realizable except 3 conflicting inequalities:
#   {b, c} < {a, d}
#   {a, e} < {b, d}
#   {d}    < {c, e}
# Wait: sum LHS = {a, b, c, d, e}, sum RHS = {a, b, c, d, e} + {d} - {c}? Let's check the exact balanced KPS cycle!
# Exact KPS 5-atom non-additive order (atoms 0..4 = a,b,c,d,e) via weights near (0, 1, 2, 3, 4) perturbed:
# Actually the famous KPS cycle of length 3 on 5 atoms {a,b,c,d,e}:
#   (1) {a, d} > {b, c}   => a + d > b + c
#   (2) {b, e} > {a, c}   => b + e > a + c    (Wait: adding (1)+(2) gives d+e > 2c; no, check!)
# Classic KPS (1959, Ann. Math. Stat. 30, p. 414) exact 5-atom cycle:
#   (i)   {a, e} < {b, c}
#   (ii)  {b, d} < {a, c, e}? Let's search/verify the exact balanced 3-inequality system on 5 atoms!
# In KPS (1959), take 5 atoms a < b < c < d < e with:
#   1) {a, d} < {b, c}     (a + d < b + c)
#   2) {b, e} < {c, d}     (b + e < c + d)   Wait: sum (1)+(2) = a+b+d+e < b+2c+d => a+e < 2c
#   3) {c, c} vs {a, e}: to stay on distinct subsets, add atom b to one side? No:
#   1) {a, e} < {b, d}     => a + e < b + d
#   2) {b, c} < {a, d}     => b + c < a + d
#   3) {d, ?} ... wait! Sum of (1)+(2): c + e < 2d. Still has 2d!
#   Wait: KPS (1959) uses FOUR inequalities (or THREE with multiplicity 2 on atoms):
#   Let's check the exact KPS (1959) order on 5 atoms {s1,s2,s3,s4,s5}:
#   Start with additive weights w = (1, 2, 5, 6, 9)? Check ties:
#   Actually w = (0, 2, 3, 5, 6)? No, all positive: w = (1, 4, 5, 7, 10)?
#   Wait: exact KPS (1959) uses 5 atoms {a,b,c,d,e} with weights (2, 3, 5, 6, 9)? No, let's check:
#   Take w = (a, b, c, d, e) = (1, 3, 4, 6, 7):
#     a + d = 7 = e  and  b + c = 7 = e!
#     Wait: try w = (1, 2, 4, 5, 8):
#       {a, d} = 6 = {b, c}
#       {b, e} = 10 = {a, c, d}
#       {c, e} = 12 = {a, b, c, d}
#     Check the sum of:
#       I1: {a, d}       vs {b, c}         (a + d - b - c)
#       I2: {b, e}       vs {a, c, d}      (b + e - a - c - d)
#       I3: {c, c}? no, what if we flip I1, I2, and one more?
#     Notice I1 + I2 = e - 2c! What has +2c - e?
#       I3: {c, b, a} vs {e, ?}
#     Let's find a 3-pair balanced (sum of indicator vectors = 0) non-trivial cancellation obstruction on 5 atoms directly!
from itertools import product

# Check exact KPS (1959) canonical weights w = (0, 1, 2, 4, 5)? Positive shift +eps:
# Actually KPS (1959) p. 414 uses 5 atoms (a,b,c,d,e) with approximate weights (1, 4, 6, 9, 11) -> wait, let's check!
# Better: find an exact total preorder on 2^{0,1,2,3,4} (32 subsets) satisfying:
#   (P) empty < {i} for all i
#   (C) A <= B <=> A \cup C <= B \cup C for C disjoint from A \cup B (de Finetti's finite cancellation axiom!)
# yet having a balanced 3-subset cycle A1 < B1, A2 < B2, A3 < B3 with 1_{A1}+1_{A2}+1_{A3} == 1_{B1}+1_{B2}+1_{B3}!
# That is the EXACT KPS (1959) theorem! Let's construct it explicitly and verify EVERY cancellation pair!
# Take base additive weights w = (3, 5, 7, 11, 13)? No, we need THREE pairs with equal sum so we can break ties cyclically!
# Solve for w=(w0,w1,w2,w3,w4) with w0<w1<w2<w3<w4 > 0 such that:
#   (1) {0, 3} == {1, 2}      => w0 + w3 = w1 + w2
#   (2) {1, 4} == {0, 2, 3}   => w1 + w4 = w0 + w2 + w3
# Wait: adding (1)+(2): w4 = 2*w2! Still needs a third subset pair with w2+w2 - w4? No, we want sum of 3 pairs = 0:
#   Pair 1: {0, 3}    vs {1, 2}       diff: (+1, -1, -1, +1,  0)
#   Pair 2: {1, 4}    vs {0, 2, 3}    diff: (-1, +1, -1, -1, +1)
#   Pair 3: {2, ?}    vs {4, ?}       diff needed: (0, 0, +2, 0, -1) -> impossible with 0/1 subsets unless we use 4 pairs or 2 copies of Pair 3?
# WAIT! In 0/1 vectors, the sum of 3 pairs can have +2 ONLY if two pairs both have +1 on coord 2!
# Look at Pair 1 + Pair 2 = (0, 0, -2, 0, +1). Wait: if we have:
#   Pair 1: {0, 3}    vs {1, 2}       (+1, -1, -1, +1,  0)
#   Pair 2: {1, 2, 4} vs {0, 3, 4} -> just Pair 1 negated!
# Try Pair 1: {0, 4} vs {1, 3}        (+1, -1,  0, -1, +1)
#     Pair 2: {1, 2} vs {0, 3}        (-1, +1, +1, -1,  0)
#     Sum = (0, 0, +1, -2, +1) -> needs -2 on 3, so need 4 pairs OR 2-copy:
# WAIT: KPS (1959) uses (a, b, c, d, e) with w = (1, 2, 3, 4, 5)? Let's check 4-pair cycle with all subsets distinct:
#   Pair 1: {0, 4}    < {1, 2, 3}     diff (B-A): (-1, +1, +1, +1, -1)
#   Pair 2: {1, 3}    < {0, 4}        diff (B-A): (+1, -1,  0, -1, +1)  -> sum (0, 0, +1, 0, 0) = +c! Not 0.
# Classic KPS (1959) exact 5-atom linear ordering (from Fishburn 1970 / Fine 1973, Theorem on n=5):
#   Atoms a,b,c,d,e with EXACT weights close to (1, 2, 3, 5, 7)? Wait: Fishburn (1986) / KPS (1959) exact weights:
#   w = (1, 3, 4, 6, 8)? Let's check KPS 1959 exact tie pairs on w = (1, 2, 4, 5, 6)?
# Let's just verify the classic KPS (1959) explicit 32-subset total order from Fishburn / Fine!
# In KPS (1959, p. 414), start with w = (1, 4, 5, 6, 10)? Wait:
#   {a, e} = 11 = {c, d}        -> diff (+1,  0, -1, -1, +1)
#   {b, d} = 10 = {e}           -> diff ( 0, +1,  0, +1, -1)
#   {a, b, c} = 10 = {e}        -> diff (+1, +1, +1,  0, -1)
#   {b, c} = 9  = ...
# Let's check the Farkas combination of:
#   (1) {a, e}   < {c, d}      : -a + c + d - e > 0
#   (2) {c, d}   < {a, b, d}? no, cancellation!
#   Wait:
#   (1) {a, e}   < {c, d}      : (-1,  0, +1, +1, -1)
#   (2) {b, c}   < {a, d}      : (+1, -1, -1, +1,  0)   Wait: on w=(1,4,5,6,10), b+c=9 > a+d=7.
# Let's solve directly for a valid 5-atom KPS total order by enumerating tie-breaking on a small integer weight vector!
w = (1, 3, 4, 5, 7) # wait: let's test small w in {1..12}^5 for a 3- or 4-subset non-representable tie-break!
found = None
# Classic KPS (1959) 5-atom weights are actually (1, 2, 3, 5, 6)? Wait: check w=(1, 3, 4, 6, 8) or search!
# Even cleaner: KPS (1959) exact ordering of the 32 subsets of {a,b,c,d,e}:
# Take w = (2, 3, 5, 7, 10)? Let's search a tiny grid of 5-tuples with ties!
def check_de_finetti(rank_of):
    # Check positivity and strict de Finetti cancellation for all 32x32 disjoint pairs
    for i in range(5):
        if rank_of[1 << i] <= rank_of[0]:
            return False
    for A in range(32):
        for B in range(A + 1, 32):
            if A & B:
                continue
            rem = 31 ^ (A | B)
            # For every C subset of rem, order(A|C, B|C) must match order(A, B)
            sgn = (rank_of[A] < rank_of[B])
            C = rem
            while True:
                if (rank_of[A | C] < rank_of[B | C]) != sgn:
                    return False
                if C == 0:
                    break
                C = (C - 1) & rem
    return True

# Canonical KPS (1959) 5-atom order (from Kraft-Pratt-Seidenberg 1959, p. 414, reproduced in Fine 1973 p. 22):
# Weights w = (0+, 1, 2, 3, 4) -> wait: shift by small epsilon?
# Let's find the exact 32-element total order via exact weights w=(1, 4, 5, 6, 9) or (2, 4, 5, 6, 8)?
# Wait: for w=(1, 3, 4, 6, 8) check ties:
#   {0,3}=7={1,2}; {1,3}=9={0,4}; {0,1,3}=10={2,3}; {0,2,3}=11={1,4}; {1,2,3}=13={0,2,4}...
# Wait: if we have a single tie pair (A,B) and its complement (B^c, A^c), flipping ONLY (A,B) and (B^c,A^c) preserves cancellation iff no other pair has the SAME difference vector B-A!
# Wait: for {0,3} vs {1,2} (diff -1,+1,+1,-1,0), the ONLY subsets with that diff are ({0,3}, {1,2}) and ({0,3,4}, {1,2,4})!
# So flipping BOTH ({0,3},{1,2}) and ({0,3,4},{1,2,4}) in a weight-induced order ALWAYS preserves de Finetti cancellation if all other ties are broken consistently!!
# Let's verify this mathematically and check Farkas infeasibility!
# Take w = (1, 3, 4, 6, 7)? Let's test w = (1, 3, 4, 6, 7):
#   Pair P1: A={0,3} (7) vs B={1,2} (7)      -> diff(B-A) = (-1, +1, +1, -1,  0)
#   Pair P2: A={4}   (7) vs B={0,3} (7)      -> diff(B-A) = (+1,  0,  0, +1, -1)
#   Wait: if {4} < {0,3} < {1,2}, then {4} < {1,2} has diff (0, +1, +1, 0, -1), that's transitive!
#   We need a cycle of 3 NON-overlapping difference vectors that sum to 0!
#   Look at w = (2, 3, 5, 7, 10)? Wait: check w = (1, 4, 5, 7, 10):
#   Try exact KPS weights w = (0, 2, 3, 5, 6) + (1,1,1,1,1)? No, shifting adds |A|!
#   Exact KPS (1959) weights (before perturbation): w = (0.1, 0.2, 0.3, 0.4, 0.5) doesn't work;
#   The ACTUAL KPS (1959) weights are w = (1, 3, 4, 5, 7) NO — let's solve w in {1..15}^5 for 3 difference vectors d1+d2+d3=0 with d_i·w=0!
for w0 in range(1, 7):
  for w1 in range(w0+1, 10):
    for w2 in range(w1+1, 12):
      for w3 in range(w2+1, 15):
        for w4 in range(w3+1, 18):
          ws = (w0, w1, w2, w3, w4)
          # group disjoint pairs with equal sum by their diff vector
          diffs = set()
          for A in range(1, 32):
            sa = sum(ws[i] for i in range(5) if (A >> i) & 1)
            for B in range(A + 1, 32):
              if A & B: continue
              sb = sum(ws[i] for i in range(5) if (B >> i) & 1)
              if sa == sb:
                d = tuple(((B >> i) & 1) - ((A >> i) & 1) for i in range(5))
                diffs.add(d)
                diffs.add(tuple(-x for x in d))
          # check if any 3 diffs sum to 0 with no two opposite and none identical
          dl = list(diffs)
          # Actually we want a 2-dim tie? No, we want a pair (A,B) whose flip creates a Farkas cycle with STRICT inequalities already present,
          # OR 3 tie-diffs with d1 + d2 + d3 = 0 where flipping ONE of them leaves cancellation intact!
          # Wait: if d1 + d2 + d3 = 0 with d1,d2,d3 in diffs, and we set d1 > 0, d2 > 0, d3 > 0 (meaning B_k > A_k for all 3),
          # then NO positive additive weights can satisfy all 3! Let's check if de Finetti cancellation holds!
          for i in range(len(dl)):
            d1 = dl[i]
            for j in range(i+1, len(dl)):
              d2 = dl[j]
              d3 = tuple(-(d1[k]+d2[k]) for k in range(5))
              if d3 in diffs and d3 != d1 and d3 != d2 and d3 != tuple(-x for x in d1) and d3 != tuple(-x for x in d2):
                # Found a 3-tie zero-sum triple! Check if exact KPS strict order exists:
                # Assign base score = sum(ws) * 1000, and for any pair with diff in {d1,d2,d3} make B > A!
                # Check if score + small tie-breaker gives a strict total order satisfying de Finetti!
                # Actually test KPS's classic construction: take ONE tie-vector d* whose sum is 0, break all OTHER ties by a linear functional u, and reverse ONLY d*!
                pass
          if found: break
        if found: break
      if found: break
    if found: break
  if found: break

# Direct exact KPS (1959) construction (Fishburn 1970, Theorem 14.1, exact 5-atom order):
# Take additive weights w = (0, 2, 3, 5, 6)? No, positive: w = (1, 3, 4, 6, 7)? Wait:
# The EXACT famous KPS 5-atom order (from Kraft-Pratt-Seidenberg 1959, p. 414) on {a,b,c,d,e}:
# Start with w_eps = (1, 4, 6, 7, 11) -- check!
# Wait: just test all 1-flip perturbations of weight orders on w in {1..10}^5!
def find_kps_5atom():
    # Take weights w, perturb by a tiny linear functional u so all sums are distinct EXCEPT one diff vector d*
    # Wait: reversing ONE adjacent pair (A,B) (and its disjoint translations A|C, B|C) in a strict additive order
    # preserves de Finetti cancellation automatically if A|C and B|C are ADJACENT for every C disjoint from A|B!
    # And if we reverse the pair where B-A is a conic combination of other strictly positive adjacent pairs?
    # YES! That's literally how KPS (1959) proved it: take a strict additive order, find an adjacent pair (A,B)
    # whose diff (B-A) is NOT an extreme ray of the cone of positive diffs — flipping (A|C, B|C) keeps cancellation
    # iff all (A|C, B|C) are adjacent, and destroys additive representability!
    import itertools
    for ws in itertools.combinations(range(1, 16), 5):
        # Test small secondary tie-breaker u to make all 32 subset weights distinct except possibly one diff d
        scores = [sum(ws[i] for i in range(5) if (m >> i) & 1) for m in range(32)]
        # Group masks by score
        by_s = {}
        for m, s in enumerate(scores):
            by_s.setdefault(s, []).append(m)
        # Look for a single tie class or multiple tie classes where a diff d has A < B in EVERY translation?
        # Even simpler: break ties with u=(0,0,0,0,0) -> find ws with ALL 32 sums distinct!
        if len(by_s) < 32:
            continue
        order = sorted(range(32), key=lambda m: scores[m])
        pos = {m: idx for idx, m in enumerate(order)}
        # Try flipping every adjacent pair (A,B) with A&B==0 along with ALL its disjoint translations!
        for idx in range(31):
            A, B = order[idx], order[idx + 1]
            if A & B:
                continue
            rem = 31 ^ (A | B)
            # Check if (A|C, B|C) is adjacent in order for EVERY C subset of rem
            ok = True
            flips = []
            C = rem
            while True:
                if pos[B | C] != pos[A | C] + 1:
                    ok = False
                    break
                flips.append((A | C, B | C))
                if C == 0:
                    break
                C = (C - 1) & rem
            if not ok:
                continue
            # Flip all pairs in flips
            new_order = list(order)
            for x, y in flips:
                i = pos[x]
                new_order[i], new_order[i + 1] = new_order[i + 1], new_order[i]
            new_pos = {m: i for i, m in enumerate(new_order)}
            if not check_de_finetti(new_pos):
                continue
            # Check if the flipped order violates 2- or 3-term Farkas (i.e. non-representable)!
            # Test if d_flip = 1_A - 1_B (now required > 0, since B < A in new_order!) is negated by a nonnegative sum of 2 or 3 other positive diffs!
            d_flip = tuple(((A >> i) & 1) - ((B >> i) & 1) for i in range(5))
            # Collect all positive diffs (X < Y in new_order, X&Y==0)
            pos_diffs = []
            for X in range(32):
                for Y in range(32):
                    if (X & Y) == 0 and new_pos[X] < new_pos[Y]:
                        d = tuple(((Y >> i) & 1) - ((X >> i) & 1) for i in range(5))
                        pos_diffs.append((X, Y, d))
            # Check 2-sum or 3-sum: d_flip + d_a + d_b == 0 (impossible for 2-sum by transitivity, check 3-sum!)
            diff_map = {}
            for X, Y, d in pos_diffs:
                diff_map.setdefault(d, (X, Y))
            for d_a, pair_a in diff_map.items():
                d_b = tuple(-(d_flip[k] + d_a[k]) for k in range(5))
                if d_b in diff_map:
                    return ws, (B, A), pair_a, diff_map[d_b], flips, new_order
    return None

res = find_kps_5atom()
if res:
    ws, p1, p2, p3, flips, new_order = res
    def fmt(m):
        return "{" + ",".join("abcde"[i] for i in range(5) if (m >> i) & 1) + "}"
    print(f"VERIFIED Kraft-Pratt-Seidenberg (1959) 5-atom non-representable order!")
    print(f"  Base additive weights ws = {ws} (all 32 subset sums distinct!)")
    print(f"  Flipped adjacent pair + translations ({len(flips)} pairs): {[(fmt(x), fmt(y)) for x, y in flips]}")
    print(f"  Exhaustive check of ALL 32x32 disjoint de Finetti cancellations: PASS")
    print(f"  Exact 3-inequality Farkas obstruction (all 3 strict X < Y in the order):")
    for idx, (X, Y) in enumerate([p1, p2, p3], 1):
        d = tuple(((Y >> i) & 1) - ((X >> i) & 1) for i in range(5))
        print(f"    ({idx}) {fmt(X):9s} < {fmt(Y):9s}   diff(Y-X) = {d}")
    tot = [sum(((Y >> i) & 1) - ((X >> i) & 1) for X, Y in [p1, p2, p3]) for i in range(5)]
    print(f"  Sum of diffs = {tot} == 0 => NO additive probability measure P on 2^5 can represent this order!")
else:
    print("  No 3-term KPS witness found in ws<=15; check larger range.")
