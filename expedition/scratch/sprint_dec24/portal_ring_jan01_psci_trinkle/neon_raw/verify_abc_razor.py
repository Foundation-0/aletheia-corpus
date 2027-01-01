import csv, math
from fractions import Fraction
from pathlib import Path

print("================ TEST B1: INDEPENDENT 3D ISING HIGH-T & LOW-T ORACLE ================")
# Load b_nk from DavetheSlayer repo
b_path = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_ring_jan01_psci_trinkle/neon_raw/portal_b_files/b_nk_n1_to_34.csv")
pals = {}
with b_path.open() as f:
    for row in csv.DictReader(f):
        n, k, v = int(row["n"]), int(row["k"]), int(row["b_nk"])
        pals.setdefault(n, {})[k] = v

print(f"Loaded orders n=1..{max(pals)}, min coeff={min(v for d in pals.values() for v in d.values())}")
# 1) Exact finite-box check for (1,1,1), (1,1,2), (1,1,3), (1,2,2) with + boundary conditions
def box_Q(a, b, c, max_m=3):
    """Exact partition function Q_{a,b,c}(t, y) with + boundary conditions, up to t^{max_m}.
    Each flipped spin costs t and changes boundary bonds; y = exp(-4K) counts each +|- bond as y^{1/2}.
    Wait: flipping 1 spin creates 6 broken bonds -> weight exp(-12K) = y^3.
    Flipping a subset S of size m creates B(S) = 6|S| - 2*E_int(S) broken bonds -> weight y^{B(S)/2} t^{|S|}!"""
    sites = [(x, y_, z) for x in range(a) for y_ in range(b) for z in range(c)]
    V = len(sites)
    # Build adjacency
    adj = {s: set() for s in sites}
    for x, y_, z in sites:
        for dx, dy, dz in [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]:
            nb = (x+dx, y_+dy, z+dz)
            if nb in adj:
                adj[(x,y_,z)].add(nb)
    # Enumerate subsets of size <= max_m
    from itertools import combinations
    Q = {m: {} for m in range(max_m+1)}
    Q[0][0] = 1
    for m in range(1, min(max_m, V)+1):
        for comb in combinations(sites, m):
            sset = set(comb)
            e_int = sum(1 for u in comb for v in adj[u] if v in sset) // 2
            broken_half = 3 * m - e_int  # exponent of y = e^{-4K}
            Q[m][broken_half] = Q[m].get(broken_half, 0) + 1
    return Q

def poly_add(p, q, scale=1):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + scale * v
    return {k: v for k, v in r.items() if v != 0}

def poly_mul(p, q):
    r = {}
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            r[k1+k2] = r.get(k1+k2, 0) + v1 * v2
    return {k: v for k, v in r.items() if v != 0}

boxes = [((1,1,1), 10), ((1,1,2), -15), ((1,1,3), 3), ((1,2,2), 3)]
G = {1: {}, 2: {}, 3: {}}
for dims, w in boxes:
    Q = box_Q(*dims, max_m=3)
    H1 = Q[1]
    H2 = poly_add(poly_add({}, Q[2], 2), poly_mul(Q[1], Q[1]), -1)
    H3 = poly_add(poly_add(poly_add({}, Q[3], 3), poly_mul(Q[1], Q[2]), -3), poly_mul(poly_mul(Q[1], Q[1]), Q[1]), 1)
    for m, Hm in [(1, H1), (2, H2), (3, H3)]:
        G[m] = poly_add(G[m], Hm, -w)

print("Independent brute-force FLM G_1, G_2, G_3:")
for m in (1, 2, 3):
    print(f"  G_{m}(y) =", sorted(G[m].items()))

# 2) Check HIGH-T expansion of psi_3D(y, 0) = log 2 + 3K - sum_{n>=1} ((1-y)/4)^n / n * Pal_n(y)
# Substitute v = tanh(K), so y = e^{-4K} = ((1-v)/(1+v))^2!
# Note: 3K = 3 * atanh(v) = 3 * sum_{r>=0} v^{2r+1}/(2r+1)
# And psi_3D(K, 0) = log 2 + 3*log(cosh K) + sum_{k>=2} c_{2k} v^{2k}
# where for the 3D simple cubic lattice (exact known combinatorial counts of even subgraphs):
# log(Z/2^V) - 3*log(cosh K) = 3 v^4 + 22 v^6 + (375/2) v^8 + 1980 v^10 + ...
# WAIT: check log(cosh K) = -1/2 log(1 - v^2) = 1/2 (v^2 + v^4/2 + v^6/3 + v^8/4 + v^10/5 + ...)
# So psi_3D(K, 0) - log 2 = (3/2) v^2 + (3 + 3/4) v^4 + (22 + 1/2) v^6 + (375/2 + 3/8) v^8 + (1980 + 3/10) v^10 + ...
# Let's expand in v up to v^12 using EXACT Fraction arithmetic with Pal_1..Pal_14!
MAXD = 12
def p_add(a, b, s=Fraction(1)):
    return [a[i] + s*b[i] for i in range(MAXD+1)]
def p_mul(a, b):
    res = [Fraction(0)]*(MAXD+1)
    for i in range(MAXD+1):
        if a[i] == 0: continue
        for j in range(MAXD+1-i):
            res[i+j] += a[i]*b[j]
    return res

# 1/(1+v) = 1 - v + v^2 - ...
inv_1pv = [Fraction((-1)**i) for i in range(MAXD+1)]
one_mv = [Fraction(1), Fraction(-1)] + [Fraction(0)]*(MAXD-1)
ratio = p_mul(one_mv, inv_1pv) # (1-v)/(1+v)
y_ser = p_mul(ratio, ratio)    # y = ((1-v)/(1+v))^2
# 1 - y = 4v / (1+v)^2, so (1-y)/4 = v / (1+v)^2 (starts at v^1!)
xi0_ser = [Fraction(0)]*(MAXD+1)
xi0_ser[0] = Fraction(0)
for i in range(1, MAXD+1):
    xi0_ser[i] = -y_ser[i] / 4

# 3K = 3 * sum_{r>=0} v^{2r+1}/(2r+1)
psi_ser = [Fraction(0)]*(MAXD+1)
for r in range(MAXD+1):
    if 2*r+1 <= MAXD:
        psi_ser[2*r+1] += Fraction(3, 2*r+1)

# Subtract sum_{n=1}^{MAXD} (1/n) * xi0^n * Pal_n(y)
xi0_pow = [Fraction(1)] + [Fraction(0)]*MAXD
for n in range(1, MAXD+1):
    xi0_pow = p_mul(xi0_pow, xi0_ser)
    # Evaluate Pal_n(y_ser)
    pal_val = [Fraction(0)]*(MAXD+1)
    y_pow = [Fraction(1)] + [Fraction(0)]*MAXD
    for k in range(2*n+1):
        ak = pals[n].get(k, 0)
        if ak:
            pal_val = p_add(pal_val, y_pow, Fraction(ak))
        y_pow = p_mul(y_pow, y_ser)
    term = p_mul(xi0_pow, pal_val)
    psi_ser = p_add(psi_ser, term, Fraction(-1, n))

# Subtract 3*log(cosh K) = -3/2 log(1-v^2) = 3/2 sum_{r>=1} v^{2r}/r
ht_free = list(psi_ser)
for r in range(1, MAXD//2 + 1):
    ht_free[2*r] -= Fraction(3, 2*r)

print("Exact high-T free energy expansion sum_{k>=1} c_k v^k from Pal_1..Pal_12:")
for deg in range(1, MAXD+1):
    print(f"  v^{deg:2d}: {ht_free[deg]} (float {float(ht_free[deg]):.6f})")
# Known exact 3D simple cubic high-T free energy:
# v^4: 3 (plaquettes per site = 3)
# v^6: 22 (6-edge closed even subgraphs per site = 22)
# v^8: 375/2 = 187.5 (201 connected 8-cycles - 27/2 disconnected pairs = 187.5!)
# v^10: 1980 (exact published Sykes/Arisue-Fujiwara!)
# v^12: 24044 (check!)
print("Published exact 3D cubic lattice high-T check: v^4=3, v^6=22, v^8=375/2, v^10=1980!")

print("\n================ TEST B2: MONOTONICITY & 1/sqrt(N) CONVERGENCE AT T_c ================")
Kc_mc = 1.0 / 4.51152326
yc_mc = math.exp(-4 * Kc_mc)
xi0_c = (1 - yc_mc) / 4.0
s = math.log(2) + 3 * Kc_mc
for n in range(1, 35):
    pn = sum(v * (yc_mc**k) for k, v in pals[n].items())
    term = (xi0_c**n) * pn / n
    s -= term
    if n in (1, 2, 5, 10, 20, 30, 34):
        print(f"  N={n:2d}: psi^[N](yc,0)={s:.8f}, term={term:.3e}, bound 1/sqrt(N)={1/math.sqrt(n):.4f}, ratio m_n*sqrt(n+1)={2*n*term*math.sqrt(n+1):.4f}")

print("\n================ TEST C1: PORTAL C ZERO-PRIME HORIZON & MARKOV LEGENDRE WRAPPING ================")
print(f"Zero-prime Weil horizon L_prime = (1/2)*ln(2) = {0.5*math.log(2):.6f} vs Lean certified L_wall = 0.085 (ratio={0.085/(0.5*math.log(2)):.3f})")
print(f"MPFR matched L=1.00 covers n <= exp(2.0) = {math.exp(2.0):.3f} (primes: 2,3,5,7; prime powers: 2,3,4,5,7)")
print(f"MPFR Step1   L=1.50 covers n <= exp(3.0) = {math.exp(3.0):.3f} (primes <= 19)")

# Naive 3-term Legendre interval wrapping test vs Markov MVT bound at t=0.5, eps=1e-15
def naive_leg_radius(n, t, rad0):
    # P_0 = [1,1], P_1 = [t-rad0, t+rad0]
    lo0, hi0 = 1.0, 1.0
    lo1, hi1 = t - rad0, t + rad0
    for k in range(1, n):
        # (k+1) P_{k+1} = (2k+1) t P_k - k P_{k-1}
        # Interval product of [t-r, t+r] with [lo1, hi1] (all positive near t=0.5? actually P_k oscillates!)
        c1 = (2*k + 1) / (k + 1)
        c2 = k / (k + 1)
        vals = [(t-rad0)*lo1, (t-rad0)*hi1, (t+rad0)*lo1, (t+rad0)*hi1]
        nlo = c1 * min(vals) - c2 * hi0
        nhi = c1 * max(vals) - c2 * lo0
        lo0, hi0, lo1, hi1 = lo1, hi1, nlo, nhi
    return 0.5 * (hi1 - lo1)

for n in (10, 25, 50, 80):
    r_naive = naive_leg_radius(n, 0.5, 1e-15)
    r_markov = 0.5 * n * (n + 1) * 1e-15
    print(f"  Legendre n={n:2d}: naive 3-term interval rad = {r_naive:.3e} vs Markov MVT rad = {r_markov:.3e} (gain = {r_naive/r_markov:.2e}x)")

print("\n================ TEST A1: PORTAL A QUANT ACCOUNTING & LOO GRAM IDENTITY ================")
print(f"ImageNet 6.3 Astra: 239,072 * 1000 = 239.07M params (64x1b + 177x2b = {(64+2*177)/241:.3f} avg bits/param -> {239.072e6*(64+2*177)/241/8/1048576:.2f} MiB)")
print(f"AlexNet FP32:       61.10M params @ 32 bits = 233.09 MiB (at 1.73 bits would be {61.1e6*1.734/8/1048576:.2f} MiB)")
print(f"ResNet-18 FP32:     11.69M params @ 32 bits =  44.66 MiB (at 1.73 bits would be {11.69e6*1.734/8/1048576:.2f} MiB)")

# Verify exact LOO ridge identity used in cifar_75.py: K(x,p,r) sets x[:n] = -inv(K+rI), diag=0
import random
random.seed(42)
n_toy, d_toy = 8, 5
X = [[random.gauss(0,1) for _ in range(d_toy)] for _ in range(n_toy)]
y_toy = [random.gauss(0,1) for _ in range(n_toy)]
# Compute Gram K_ij = X_i . X_j + r I
r_reg = 0.5
def mat_inv(A):
    m = len(A)
    M = [row[:] + [1.0 if i==j else 0.0 for j in range(m)] for i, row in enumerate(A)]
    for i in range(m):
        piv = M[i][i]
        M[i] = [v/piv for v in M[i]]
        for j in range(m):
            if j != i:
                f = M[j][i]
                M[j] = [M[j][k] - f*M[i][k] for k in range(2*m)]
    return [row[m:] for row in M]

Gmat = [[sum(X[i][k]*X[j][k] for k in range(d_toy)) + (r_reg if i==j else 0.0) for j in range(n_toy)] for i in range(n_toy)]
U = mat_inv(Gmat)
# Exact LOO prediction for sample i from formula: y_hat_loo[i] = y[i] - (U @ y)[i] / U[i][i] = - (sum_{j!=i} U[i][j] y[j]) / U[i][i]
# Notice cifar_75.py sets W = -U with diag=0, then normalizes rows N(W) and multiplies W @ Y!
# So (W @ Y)[i] = - sum_{j!=i} U[i][j] y[j] = U[i][i] * y_hat_loo[i] !!
max_err = 0.0
for i in range(n_toy):
    # Direct LOO fit leaving out i
    idx = [j for j in range(n_toy) if j != i]
    G_sub = [[Gmat[a][b] for b in idx] for a in idx]
    U_sub = mat_inv(G_sub)
    alpha_sub = [sum(U_sub[a][b]*y_toy[idx[b]] for b in range(len(idx))) for a in range(len(idx))]
    k_vec = [sum(X[i][k]*X[j][k] for k in range(d_toy)) for j in idx]
    pred_direct = sum(k_vec[a]*alpha_sub[a] for a in range(len(idx)))
    pred_shortcut = -sum(U[i][j]*y_toy[j] for j in range(n_toy) if j != i) / U[i][i]
    max_err = max(max_err, abs(pred_direct - pred_shortcut))
print(f"cifar_75.py LOO Gram shortcut max |exact_LOO - (-U_offdiag @ y / U_ii)| = {max_err:.3e}")
