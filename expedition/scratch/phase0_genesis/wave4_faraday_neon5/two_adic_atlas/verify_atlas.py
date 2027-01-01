import math
from fractions import Fraction

def mm(A, B): return [[sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
def mp(A, k):
    R = [[Fraction(1 if i==j else 0) for j in range(3)] for i in range(3)]
    for _ in range(k): R = mm(R, A)
    return R
def step(a, b, c, d, x2, x1, x0): return (x0//2 - a*x1 - b*x2) if (x0%2==0) else (c*x0 + d*x1)
def v2(n):
    n = abs(n); v = 0
    while n and n % 2 == 0: n //= 2; v += 1
    return v
def sqrt2(D, bits):
    assert D % 8 == 1
    r = 1
    for k in range(3, bits):
        if (r*r - D) % (1 << (k+1)) != 0: r += 1 << (k-1)
    return r

def block_quad(a, b, c, d, r, k):
    M0 = [[Fraction(0),Fraction(1),Fraction(0)],[Fraction(0),Fraction(0),Fraction(1)],[Fraction(-b),Fraction(-a),Fraction(1,2)]]
    M1 = [[Fraction(0),Fraction(1),Fraction(0)],[Fraction(0),Fraction(0),Fraction(1)],[Fraction(0),Fraction(d),Fraction(c)]]
    M = mm(mp(M0, k), mp(M1, r))
    m11, m12, m21, m22 = M[1][1], M[1][2], M[2][1], M[2][2]
    tr, det = m11+m22, m11*m22 - m12*m21
    den = math.lcm(tr.denominator, det.denominator)
    A, B, C = den, -int(tr*den), int(det*den)
    g = math.gcd(math.gcd(abs(A), abs(B)), abs(C))
    A, B, C = A//g, B//g, C//g
    if A < 0: A, B, C = -A, -B, -C
    return A, B, C, B*B - 4*A*C, m11, m12

# Class (i): 10 exact all-nonzero rational divergent rays (Delta = m^2, integer |lambda_-| > 1)
CLASS1 = [
    (-2,-1,-1, 1, 2, 2,  3, (0, 0,-1)), (-1,-1, 2, 1, 1, 2,  5, (0,-4,-7)),
    (-1, 1,-2,-1, 1, 2, -3, (0, 0, 1)), (-1, 1,-2, 1, 1, 2, -3, (0, 0, 1)),
    (-1, 1,-1, 1, 2, 3, -3, (0,-2, 1)), ( 1, 1, 2,-1, 1, 2, -3, (0, 0, 1)),
    ( 1, 1, 2, 1, 1, 2, -3, (0, 0, 1)), ( 2,-1,-1,-1, 2, 3, -5, (0,-2,13)),
    ( 2,-1, 1, 1, 2, 2, -3, (0, 0, 1)), ( 2, 1, 1,-1, 2, 3,  5, (0, 2,-1)),
]
for a,b,c,d,r,k,lam,seed in CLASS1:
    A,B,C,D,_,_ = block_quad(a,b,c,d,r,k)
    assert D > 0 and math.isqrt(D)**2 == D and D % 8 == 1 and A*lam*lam + B*lam + C == 0
    x2, x1, x0 = seed; L = r + k; pat = [1]*r + [0]*k
    for t in range(10 * L):
        assert (x0 & 1) == pat[t % L]
        x2, x1, x0 = x1, x0, step(a,b,c,d,x2,x1,x0)
    assert (x1, x0) == (seed[1] * (lam**10), seed[2] * (lam**10))
print(f"[CLASS i]  {len(CLASS1)}/10 exact integer divergent rays verified (10 blocks -> exact lam^10, D=m^2==1 mod 8)")

# Class (ii): 8 globally locked quadratic-irrational Z_2\Q escape rays (D != sq, D == 1 mod 8)
CLASS2 = [
    ( 1, 1, 1, 1, 2, 6,  4329), ( 1,-1,-1, 1, 2, 4,  345),
    ( 1,-1, 1, 1, 2, 3,    -7), ( 0,-1, 1,-1, 2, 3,  -23),
    (-1,-1,-2, 0, 1, 6,   145), ( 1,-1, 2, 0, 1, 6,  113),
    (-1,-1, 0,-1, 1, 6,  2633), ( 1,-1, 0, 1, 1, 6,  473),
]
for a,b,c,d,r,k,expD in CLASS2:
    A,B,C,D,m11,m12 = block_quad(a,b,c,d,r,k)
    s = v2(A)
    assert D == expD and D % 8 == 1 and (D < 0 or math.isqrt(D)**2 != D) and s >= 1 and v2(B)==0 and v2(C)==0
    bits = 60; sq = sqrt2(D, bits+s+2)
    lam = next((( (-B+sgn*sq) >> (s+1) ) * pow(A>>s, -1, 1<<bits)) % (1<<bits)
               for sgn in (1,-1) if (-B+sgn*sq) % (1<<(s+1)) == 0)
    d12 = math.lcm(m11.denominator, m12.denominator)
    u1, u0 = (-int(m12*d12)) % (1<<bits), (int(m11*d12) - d12*lam) % (1<<bits)
    sh = min(v2(u1), v2(u0)); x1, x0 = (u1>>sh)%(1<<(bits-sh)), (u0>>sh)%(1<<(bits-sh))
    x2 = 0; L = r + k; pat = [1]*r + [0]*k; match = 0
    for t in range((bits - sh)//s * L + L):
        if (x0 & 1) != pat[t % L]: break
        match += 1; x2, x1, x0 = x1, x0, step(a,b,c,d,x2,x1,x0)
    assert match >= (bits - sh - 4)//s * L
    print(f"  [CLASS ii] ({a:2d},{b:2d},{c:2d},{d:2d}) w=1^{r}0^{k} D={D:5d} (mod8={D%8}) repel=2^{s} -> 60-bit Hensel ray matches {match} steps ({match//L} blocks)")

# Class (iii): pure zero contraction (0,0,-1,1) & rational unit ray (-1,-1,-1,-1)
for x in range(-5,6):
    for y in range(-5,6):
        for z in range(-5,6):
            a2,a1,a0 = x,y,z
            for _ in range(30): a2,a1,a0 = a1,a0,step(0,0,-1,1,a2,a1,a0)
            assert (a2,a1,a0) == (0,0,0)
A,B,C,D,_,_ = block_quad(-1,-1,-1,-1, 2, 2)
assert D == 1 and A - B + C == 0 # lam = -1 unit ray -> exact 8-cycle from (0,0,1)
u2,u1,u0 = 0,0,1
for _ in range(8): u2,u1,u0 = u1,u0,step(-1,-1,-1,-1,u2,u1,u0)
assert (u2,u1,u0) == (0,0,1)
print("[CLASS iii] (0,0,-1,1) 1331/1331->(0,0,0) & (-1,-1,-1,-1) D=1^2 lam=-1 exact 8-cycle verified")
print("ALL 2-ADIC ATLAS VERIFICATIONS PASSED")
