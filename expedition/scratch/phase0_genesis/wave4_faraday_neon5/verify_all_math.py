from fractions import Fraction

print("=== 1. VERIFY C1's 2-ADIC ESCAPE RAY == EXACT Q(sqrt(481)) EIGENVECTOR TO 60 BITS! ===")
# M8 = M0^6 M1^2 on (x2, x1, x0):
# From check_proofs2.py:
#   M8[1][1] = 155/32, M8[1][2] = 125/16
#   M8[2][1] = 135/64, M8[2][2] = 113/32
# Wait: align with state (c, 4v, -2v) where step 0 is EVEN (-2v), step 1 is EVEN (-5v-c), ...
# Wait: in check_proofs.py, parity word from (c_lim, 4, -2) was:
#   0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, ...
# That means AT t=0, state is (c_lim, 4, -2) -> step 0 is M0 (0), then step 1 is M1 (1), step 2 is M1 (1), then M0^6!
# Wait: so state at t=1 (after 1 step M0) is (4, -2, -5 - c_lim), which starts the repeating block M0^6 * M1^2!!
# Let's check! If (x2, x1, x0) at t=1 is (4, -2, y) where y = -5 - c_lim (ODD!),
# then the 2D eigenvector (x1, x0) = (-2, y) of M8[1:3, 1:3] for the 2-adic UNIT eigenvalue lam_- = (67 - 3*sqrt(481))/16 satisfies:
#   (155/32)*(-2) + (125/16)*y = lam_- * (-2)
#   => -155/16 + (125/16)*y = -2 * lam_-
#   => 125*y = 155 - 32*lam_- = 155 - 2*(67 - 3*sqrt(481)) = 21 + 6*sqrt(481)
#   => c_lim = -5 - y = -5 - (21 + 6*sqrt(481))/125 = (-646 - 6*sqrt(481)) / 125 !!

# Compute sqrt(481) in Z_2 mod 2^60 via Hensel lifting!
def sqrt_2adic(D, bits):
    assert D % 8 == 1
    r = 1
    for k in range(3, bits):
        mod = 1 << (k + 1)
        # r^2 = D mod 2^k -> lift
        if (r*r - D) % mod != 0:
            r += 1 << (k - 1)
    assert (r*r - D) % (1 << bits) == 0
    return r

bits = 60
mod = 1 << bits
s481 = sqrt_2adic(481, bits)
# Try BOTH signs of sqrt(481) in Z_2!
inv125 = pow(125, -1, mod)
for sgn in (+1, -1):
    c_pred = ((-646 - 6 * sgn * s481) * inv125) % mod
    # Test c_pred in C1 starting at (c_pred, 4, -2)!
    x2, x1, x0 = c_pred, 4, -2
    pword = []
    for t in range(160):
        pword.append(x0 & 1)
        x2, x1, x0 = x1, x0, ((x0 // 2 - x1 - x2) if (x0 % 2 == 0) else (x0 + x1))
    pw = ''.join(map(str, pword))
    # Count how many consecutive '01100000' blocks match!
    # Wait: pattern after leading '0' is '11000000' repeated!
    rep = '0' + '11000000' * 20
    match_len = 0
    while match_len < len(pw) and pw[match_len] == rep[match_len]: match_len += 1
    print(f"  sgn={sgn:+d}: c_pred mod 2^30 = {c_pred % (1<<30)} (hex {hex(c_pred % (1<<30))}) | parity match = {match_len} steps ({match_len//8} bounces)!")

# Check k=5 kernel vector of M0^5 M1^2:
M0 = [[Fraction(0), Fraction(1), Fraction(0)],
      [Fraction(0), Fraction(0), Fraction(1)],
      [Fraction(-1), Fraction(-1), Fraction(1, 2)]]
M1 = [[Fraction(0), Fraction(1), Fraction(0)],
      [Fraction(0), Fraction(0), Fraction(1)],
      [Fraction(0), Fraction(1), Fraction(1)]]
def mm(A, B): return [[sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
def mp(A, k):
    R = [[Fraction(1 if i==j else 0) for j in range(3)] for i in range(3)]
    for _ in range(k): R = mm(R, A)
    return R
M_k5 = mm(mp(M0, 5), mm(M1, M1))
print("\n  M_k5 = M0^5 M1^2 (check kernel vector):")
for r in M_k5: print("   ", [str(x) for x in r])
# Kernel vector has x1/x0 = -M_k5[1][2]/M_k5[1][1] -> let's check integer (0, x1, x0) under C1!
x1_k, x0_k = -M_k5[1][2].numerator * M_k5[1][1].denominator, M_k5[1][1].numerator * M_k5[1][2].denominator
import math
g = math.gcd(abs(x1_k), abs(x0_k))
x1_k //= g; x0_k //= g
print(f"  k=5 kernel vector (0, {x1_k}, {x0_k}): parities mod 2 = (0, {x1_k%2}, {x0_k%2})")
# Run C1 on (0, x1_k, x0_k)!
x2, x1, x0 = 0, x1_k, x0_k
seq = [x0]
for _ in range(25):
    x2, x1, x0 = x1, x0, ((x0 // 2 - x1 - x2) if (x0 % 2 == 0) else (x0 + x1))
    seq.append(x0)
print(f"  C1 orbit from k=5 kernel vector: {seq[:12]}")

print("\n=== 2. VERIFY MIRACLE 1 TRACE MAP OVER F_9 (A_6 = PSL(2,9)) ===")
# F_9 = F_3[i] with i^2 = -1 (2 mod 3)
def f9_add(a, b): return ((a[0]+b[0])%3, (a[1]+b[1])%3)
def f9_sub(a, b): return ((a[0]-b[0])%3, (a[1]-b[1])%3)
def f9_mul(a, b): return ((a[0]*b[0] - a[1]*b[1])%3, (a[0]*b[1] + a[1]*b[0])%3)
F9 = [(a, b) for a in range(3) for b in range(3)]
TWO = (2, 0)
pers = {}
maxT = 0
for u0 in F9:
    for u1 in F9:
        a, b = u0, u1
        seen = {}
        t = 0
        while (a, b) not in seen:
            seen[(a, b)] = t
            a2 = f9_mul(a, a)
            bm2 = f9_sub(b, TWO)
            c = f9_add(TWO, f9_mul(f9_mul(a2, f9_mul(bm2, bm2)), f9_sub(f9_sub(a2, b), TWO)))
            a, b = b, c
            t += 1
        P = t - seen[(a, b)]
        T = seen[(a, b)]
        if T > maxT: maxT = T
        pers[P] = pers.get(P, 0) + 1
print(f"  F_9 (81 pairs): maxT={maxT}, trace_periods={sorted(pers.items())}")
# Check roots of Q(u) = (u^2 - u - 1)(u^3 - 2u^2 - u + 1) in F_9!
roots_5 = [u for u in F9 if f9_sub(f9_sub(f9_mul(u,u), u), (1,0)) == (0,0)]
roots_7 = [u for u in F9 if f9_add(f9_sub(f9_sub(f9_mul(u,f9_mul(u,u)), f9_mul((2,0),f9_mul(u,u))), u), (1,0)) == (0,0)]
print(f"  Roots of u^2-u-1 in F_9: {roots_5}")
print(f"  Roots of u^3-2u^2-u+1 in F_9: {roots_7}")
# Print the 2-cycle(s) in F_9!
for u0 in F9:
    for u1 in F9:
        a, b = u0, u1
        a2 = f9_mul(a, a); bm2 = f9_sub(b, TWO)
        c = f9_add(TWO, f9_mul(f9_mul(a2, f9_mul(bm2, bm2)), f9_sub(f9_sub(a2, b), TWO)))
        b2 = f9_mul(b, b); cm2 = f9_sub(c, TWO)
        d = f9_add(TWO, f9_mul(f9_mul(b2, f9_mul(cm2, cm2)), f9_sub(f9_sub(b2, c), TWO)))
        if (b, c) != (a, b) and (c, d) == (a, b):
            print(f"  F_9 2-cycle: {a} <-> {b}")
