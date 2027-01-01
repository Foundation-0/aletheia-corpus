import math
from fractions import Fraction

print("=== 1. EXACT ALGEBRAIC ANALYSIS OF C1'S 8-STEP BOUNCE MATRIX M_8 = M_0^6 M_1^2 ===")
def matmul(A, B):
    n = len(A)
    return [[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

def matpow(A, k):
    n = len(A)
    R = [[Fraction(1 if i==j else 0) for j in range(n)] for i in range(n)]
    for _ in range(k): R = matmul(R, A)
    return R

M0 = [[Fraction(0), Fraction(1), Fraction(0)],
      [Fraction(0), Fraction(0), Fraction(1)],
      [Fraction(-1), Fraction(-1), Fraction(1, 2)]]
M1 = [[Fraction(0), Fraction(1), Fraction(0)],
      [Fraction(0), Fraction(0), Fraction(1)],
      [Fraction(0), Fraction(1), Fraction(1)]]

M1_2 = matmul(M1, M1)
for k in range(2, 10):
    Mk = matmul(matpow(M0, k), M1_2)
    # Note: col 0 of M1 is 0, so col 0 of M1_2 is 0, wait: M1_2 has row 0 = [0,0,1], row 1 = [0,1,1], row 2 = [0,1,2] -> col 0 is ALL ZERO!
    # So the nonzero eigenvalues are the 2x2 submatrix Mk[1:3, 1:3]!
    a, b = Mk[1][1], Mk[1][2]
    c, d = Mk[2][1], Mk[2][2]
    tr = a + d
    det = a*d - b*c
    disc = tr*tr - 4*det
    # Multiply by 2^(2k) to clear denom!
    # Check 2-adic valuations of tr, det, disc!
    def v2(f):
        if f == 0: return 999
        num, den = abs(f.numerator), f.denominator
        v = 0
        while num % 2 == 0: num //= 2; v += 1
        while den % 2 == 0: den //= 2; v -= 1
        return v
    # Check if disc is a rational square!
    dn, dd = disc.numerator, disc.denominator
    is_sq = (dn >= 0 and math.isqrt(dn)**2 == dn and math.isqrt(dd)**2 == dd)
    # Check if odd part of disc == 1 mod 8 (so square in Q_2!)
    v2d = v2(disc)
    odd_d = (disc.numerator // (1 << max(0, v2d))) * (1 << max(0, -v2d)) if disc != 0 else 0
    # simpler:
    num, den = disc.numerator, disc.denominator
    while num % 2 == 0 and num != 0: num //= 2
    while den % 2 == 0: den //= 2
    q2_sq = (v2d % 2 == 0) and (((num * pow(den, -1, 8)) % 8) == 1)
    print(f"  k={k}: tr={tr} (v2={v2(tr)}), det={det} (v2={v2(det)}), disc={disc} (v2={v2d}, rat_sq={is_sq}, Q2_sq={q2_sq})")

# Check the EXACT 2-adic eigenvector of M_8 (k=6) against c_lim = 765452900 mod 2^30!!
M8 = matmul(matpow(M0, 6), M1_2)
print("\n  EXACT M8 = M0^6 M1^2:")
for row in M8: print("   ", [str(x) for x in row])
# Wait: starting from (c, 4, -2), step 1 is even (-2 -> -5-c), then let's align with our state (x2, x1, x0) at the two consecutive odds (b, c)!
# From (a, b, c) with b, c odd -> after M1^2? No, after 1 odd step from (b, c) we get b+c even!
# Wait: parity word was 0 1 1 0 0 0 0 0 0 1 1 ...
# Notice starting at (x2, x1, x0) = (even, odd, odd), head x0 is ODD -> 1 odd step (M1) gives even!
# Wait why TWO 1s in 0110000001100000?! Because the step BEFORE had x0=odd (from even -> odd), THEN x0=odd (odd+even=odd), THEN odd+odd=even!
# So the repeating 8-step block is: 2 ODD steps (M1^2) followed by 6 EVEN steps (M0^6)!!
# Let's check the 2-adic root of lambda^2 - tr*lambda + det = 0 for k=6!
a, b, c, d = M8[1][1], M8[1][2], M8[2][1], M8[2][2]
tr = a + d; det = a*d - b*c; disc = tr*tr - 4*det
print(f"  k=6 exact char poly on non-zero 2D space: 64*lam^2 - {int(tr*64)}*lam + {int(det*64)} = 0")
# Wait: scale so integer poly:
A6 = 64
B6 = -int(tr * 64)
C6 = int(det * 64)
g = math.gcd(math.gcd(A6, abs(B6)), abs(C6))
A6 //= g; B6 //= g; C6 //= g
print(f"  Primitive quadratic: {A6}*lam^2 + ({B6})*lam + ({C6}) = 0, disc = {B6*B6 - 4*A6*C6}")
# Solve in Z_2 mod 2^30!
# Notice B6 is odd or even? Let's check!
D6 = B6*B6 - 4*A6*C6
print(f"  D6 = {D6}, D6 mod 8 = {D6 % 8}, sqrt(D6) in R = {math.sqrt(D6) if D6>0 else 'complex'}")

# Also verify ALL periodic parity words of C1 of length <= 10!
print("\n=== 1B. CHECK IF ANY OTHER PERIODIC PARITY WORD OF C1 HAS A RATIONAL EIGENVECTOR! ===")
# Valid words in C1: every '1' is either (*,0,1)->1->0 (pair 11) or (*,1,1)->0 (single 1 if preceded by 1).
# So EVERY cyclic parity word decomposes into blocks of '11' + '0'^k (k >= 1)!
# Wait: what about k = 1, 2, 3, 4, 5, 6, 7, 8? Already printed k=2..9 above! Let's also check k=1!
M_k1 = matmul(M0, M1_2)
print(f"  k=1: tr={M_k1[1][1]+M_k1[2][2]}, det={M_k1[1][1]*M_k1[2][2]-M_k1[1][2]*M_k1[2][1]}")

print("\n=== 2. VERIFY EXACT 2l x 2l BLOCK REDUCTION FOR K(H[K_t]) ===")
import sys
sys.path.insert(0, '.')
from verify_t2_blowup import snf_exact, cycle, prism, petersen, Kmm, circ12, Q3, mobius

def verify_block(name, adj, ts=(2,3,4,5)):
    l = len(adj); d = sum(adj[0])
    for t in ts:
        if l*t > 48: continue
        V = l * t
        M = [[0]*V for _ in range(V)]
        for i in range(l):
            for j in range(l):
                if i==j or adj[i][j]:
                    for a in range(t):
                        for b in range(t): M[i*t+a][j*t+b] = -1
        for u in range(V): M[u][u] = (d+1)*t - 1
        s_full = sorted(snf_exact(M))
        B = [[0]*(2*l) for _ in range(2*l)]
        for i in range(l):
            B[i][i] = (d+1)*t
            B[l+i][l+i] = t * d
            B[l+i][i] = -1
            for j in range(l):
                if adj[i][j]:
                    B[l+i][j] = -1
                    B[l+i][l+j] = -t
        s_B = snf_exact(B)
        s_pred = sorted([(d+1)*t]*(l*(t-2)) + s_B)
        assert s_full == s_pred, f"MISMATCH on {name} t={t}!"
    print(f"  {name:10s} (l={l:2d}, d={d}): 100% EXACT UNIMODULAR BLOCK MATCH across t={ts}")

for nm, G in [("C_5", cycle(5)), ("C_6", cycle(6)), ("C_9", cycle(9)), ("P_3", prism(3)),
              ("P_4/Q_3", Q3()), ("M_4", mobius(4)), ("M_5", mobius(5)), ("K_3,3", Kmm(3)),
              ("K_4,4", Kmm(4)), ("Petersen", petersen()), ("C_7(1,2)", circ12(7)), ("C_8(1,2)", circ12(8))]:
    verify_block(nm, G)

print("\n=== 3. CHECK C4 PARITY-BLOCK SPECTRAL RADII (EXACT CONTRACTION PROOF HUNT!) ===")
# In C4:
#   M0 (even): (x2,x1,x0) -> (x1, x0, x0/2 - x2)
#   M1 (odd):  (x2,x1,x0) -> (x1, x0, x1 + 1)  [linear part L1 = [[0,1,0],[0,0,1],[0,1,0]]]
# Remember: when x0 is odd:
#   - if x1 odd:  next is even -> L0 * L1! (2 steps)
#   - if x1 even: next is odd, then even -> L0 * L1^2! (3 steps)
L0 = [[Fraction(0), Fraction(1), Fraction(0)],
      [Fraction(0), Fraction(0), Fraction(1)],
      [Fraction(-1), Fraction(0), Fraction(1, 2)]]
L1 = [[Fraction(0), Fraction(1), Fraction(0)],
      [Fraction(0), Fraction(0), Fraction(1)],
      [Fraction(0), Fraction(1), Fraction(0)]]
# Compute eigenvalues (approx norm via power method or exact char poly) of L0^k * L1 and L0^k * L1^2!
for name, P in [("L0^k * L1", L1), ("L0^k * L1^2", matmul(L1, L1))]:
    print(f"  {name}:")
    for k in range(1, 9):
        A = matmul(matpow(L0, k), P)
        # Since col 0 of L1 is 0, A has col 0 = 0! So non-zero eigenvalues are from 2x2 A[1:3, 1:3]!
        tr = A[1][1] + A[2][2]
        det = A[1][1]*A[2][2] - A[1][2]*A[2][1]
        # Exact spectral radius check: rho < 1 iff |det| < 1 and |tr| < 1 + det! (Jury criterion for 2x2!)
        strict_contract = (abs(det) < 1) and (abs(tr) < 1 + det)
        print(f"    k={k}: tr={str(tr):>10s}, det={str(det):>10s} | rho<1 (Jury exact) = {strict_contract}")
