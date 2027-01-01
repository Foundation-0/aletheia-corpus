import math
from fractions import Fraction

def mm(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

def mp(A, k):
    R = [[Fraction(1 if i==j else 0) for j in range(3)] for i in range(3)]
    for _ in range(k): R = mm(R, A)
    return R

def v2_int(n):
    if n == 0: return 999
    n = abs(n); v = 0
    while n % 2 == 0: n //= 2; v += 1
    return v

def sqrt_2adic(D_odd, bits):
    assert D_odd % 8 == 1
    r = 1
    for k in range(3, bits):
        if (r*r - D_odd) % (1 << (k+1)) != 0:
            r += 1 << (k-1)
    return r

def step_map(a, b, c, d, x2, x1, x0):
    return (x0 // 2 - a*x1 - b*x2) if (x0 % 2 == 0) else (c*x0 + d*x1)

def check_admissible_ray(a, b, c, d, r_odd, k_even, bits=48):
    # M = M0^k * M1^r on (x2, x1, x0). Col 0 of M1 is 0 -> non-zero 2x2 is M[1:3, 1:3].
    M0 = [[Fraction(0), Fraction(1), Fraction(0)],
          [Fraction(0), Fraction(0), Fraction(1)],
          [Fraction(-b), Fraction(-a), Fraction(1, 2)]]
    M1 = [[Fraction(0), Fraction(1), Fraction(0)],
          [Fraction(0), Fraction(0), Fraction(1)],
          [Fraction(0), Fraction(d), Fraction(c)]]
    M = mm(mp(M0, k_even), mp(M1, r_odd))
    m11, m12, m21, m22 = M[1][1], M[1][2], M[2][1], M[2][2]
    tr = m11 + m22
    det = m11*m22 - m12*m21
    # Clear denominators: A*lam^2 + B*lam + C = 0
    den = math.lcm(tr.denominator, det.denominator)
    A = den
    B = -int(tr * den)
    C = int(det * den)
    g = math.gcd(math.gcd(abs(A), abs(B)), abs(C))
    if g == 0: return None
    A //= g; B //= g; C //= g
    if A < 0: A, B, C = -A, -B, -C
    # Need 2-adic unit root (v2(C) == v2(B) < v2(A))!
    if A == 0 or C == 0 or v2_int(B) != 0 or v2_int(C) != 0 or v2_int(A) < 1:
        return None
    D = B*B - 4*A*C
    assert D % 8 == 1, f"Hensel violation! {A},{B},{C} -> D={D}"
    s_repel = v2_int(A)
    is_sq = (D >= 0 and math.isqrt(D)**2 == D)
    # Solve for unit root lam_- in Z_2 mod 2^bits!
    # Wait: 2*A*lam = -B +- sqrt(D). Since 2*A has v2 = s+1, pick sign matching B mod 2^(s+2)!
    mod = 1 << (bits + s_repel + 2)
    sq = math.isqrt(D) if is_sq else sqrt_2adic(D, bits + s_repel + 2)
    # Try both signs to find the one with (-B + sgn*sq) divisible by 2*A!
    lam_mod = None; lam_exact = None
    for sgn in (+1, -1):
        num = (-B + sgn * sq)
        if is_sq:
            f = Fraction(num, 2*A)
            if v2_int(f.numerator) == 0 and v2_int(f.denominator) == 0:
                lam_exact = f
                lam_mod = (f.numerator * pow(f.denominator, -1, 1 << bits)) % (1 << bits)
                break
        else:
            if (num % (1 << (s_repel + 1))) == 0:
                A_odd = A >> s_repel
                lam_mod = ((num >> (s_repel + 1)) * pow(A_odd, -1, 1 << bits)) % (1 << bits)
                break
    if lam_mod is None: return None
    # Now build eigenvector (0, x1, x0) of M[1:3,1:3] for lam_-:
    # (m11 - lam)*x1 + m12*x0 = 0 -> x1 = -m12, x0 = m11 - lam (scaled to integers in Z_2)
    # Check actual parity word starting from (0, x1, x0) for 4*(r+k) steps!
    modB = 1 << bits
    # Convert m11, m12 to exact integers times 2^-e
    d12 = math.lcm(m11.denominator, m12.denominator)
    # Wait: d12 is a power of 2!
    p11 = int(m11 * d12); p12 = int(m12 * d12)
    # Note (p11 - d12*lam)*x1 + p12*x0 = 0
    # Choose primitive (x1, x0) in Z_2^2!
    u1 = (-p12) % modB
    u0 = (p11 - d12 * lam_mod) % modB
    # Strip common powers of 2
    shift = min(v2_int(u1), v2_int(u0))
    if shift >= bits - 10: return None
    x1 = (u1 >> shift) % (1 << (bits - shift))
    x0 = (u0 >> shift) % (1 << (bits - shift))
    # Verify exact parity word: r_odd '1's followed by k_even '0's, repeated at least 3 times!
    # Wait: we need x0 ODD at start!
    if (x0 & 1) == 0: return None
    expected = [1]*r_odd + [0]*k_even
    L = r_odd + k_even
    cx2, cx1, cx0 = 0, x1, x0
    match = 0
    for t in range(min(4*L, bits - shift - 4)):
        if (cx0 & 1) != expected[t % L]: break
        match += 1
        nx = step_map(a, b, c, d, cx2, cx1, cx0)
        cx2, cx1, cx0 = cx1, cx0, nx
    if match < 3 * L:
        return None
    # If rational, also get exact integer eigenvector (0, qx1, qx0) and check exact integer dynamics!
    rat_vec = None
    if is_sq and lam_exact is not None:
        v1 = -m12
        v0 = m11 - lam_exact
        lcmd = math.lcm(v1.denominator, v0.denominator)
        iv1, iv0 = int(v1 * lcmd), int(v0 * lcmd)
        gg = math.gcd(abs(iv1), abs(iv0))
        iv1 //= gg; iv0 //= gg
        # Verify exact integer parity word for 3*L steps AND check scaling!
        cx2, cx1, cx0 = 0, iv1, iv0
        ok_int = True
        for t in range(L):
            if (cx0 & 1) != expected[t]: ok_int = False; break
            nx = step_map(a, b, c, d, cx2, cx1, cx0)
            cx2, cx1, cx0 = cx1, cx0, nx
        # Check if (cx1, cx0) == lam_exact * (iv1, iv0)!
        if ok_int and cx1 * lam_exact.denominator == iv1 * lam_exact.numerator and cx0 * lam_exact.denominator == iv0 * lam_exact.numerator:
            rat_vec = (iv1, iv0, lam_exact)
    return {
        "a":a, "b":b, "c":c, "d":d, "r":r_odd, "k":k_even,
        "A":A, "B":B, "C":C, "D":D, "s":s_repel, "is_sq":is_sq,
        "match":match, "rat_vec":rat_vec, "lam_exact":lam_exact
    }

# Scan ALL (a,b,c,d) in {-2..2}^4 with a,b,c,d != 0 (or b!=0, d!=0) for admissible 1-block 2-adic escape rays!
# Wait: test ALL 625 tuples!
hits_irrat = []
hits_rat_div = []
hits_rat_per = []
for a in range(-2, 3):
    for b in range(-2, 3):
        for c in range(-2, 3):
            for d in range(-2, 3):
                if c == 0 and d == 0: continue
                for r in (1, 2):
                    for k in range(1, 9):
                        res = check_admissible_ray(a, b, c, d, r, k)
                        if res is None: continue
                        if not res["is_sq"]:
                            hits_irrat.append(res)
                        else:
                            if res["rat_vec"] is not None:
                                lam = res["lam_exact"]
                                if abs(lam) > 1: hits_rat_div.append(res)
                                else: hits_rat_per.append(res)

print(f"=== EXACT 2-ADIC ESCAPE-RAY CENSUS OVER {{-2..2}}^4 (1-block M0^k M1^r, r<=2, k<=8) ===")
print(f"  Quadratic-irrational Z_2\\Q rays (D!=sq, D==1 mod 8): {len(hits_irrat)}")
print(f"  Rational DIVERGENT integer rays (D=sq, |lam|>1):     {len(hits_rat_div)}")
print(f"  Rational PERIODIC/CONTRACTING rays (D=sq, |lam|<=1): {len(hits_rat_per)}")

# Cross-check which hits_irrat are LOCKED (global finite cycle!) vs MIXED/DIV!
print("\n=== ALL QUADRATIC-IRRATIONAL Z_2\\Q RAYS (checking global behavior!) ===")
def test_tuple_behavior(a, b, c, d):
    # Quick exact check on 80 seeds (box + large random)
    seeds = [(x,y,z) for x in (-2,-1,0,1,2) for y in (-1,0,1) for z in (-1,0,1) if (x or y or z)]
    seeds += [(1234567, -9876543, 5555555), (1000003, 2000007, -3000001), (1<<25, -(1<<24), (1<<23)-1)]
    pers = set()
    for sx, sy, sz in seeds:
        t2,t1,t0 = sx,sy,sz; h2,h1,h0 = sx,sy,sz
        pw, lam, st = 1, 1, 0
        while st < 1500:
            nx = step_map(a,b,c,d,h2,h1,h0)
            if abs(nx) > (1<<90): return ("DIV", sorted(pers))
            h2,h1,h0 = h1,h0,nx; st += 1
            if (h2,h1,h0) == (t2,t1,t0): break
            if lam == pw: t2,t1,t0 = h2,h1,h0; pw <<= 1; lam = 0
            lam += 1
        if st >= 1500: return ("DIV", sorted(pers))
        pers.add(lam)
    return ("LOCK", sorted(pers))

lock_irrat = []
div_irrat = []
seen_t = set()
for h in hits_irrat:
    key = (h["a"], h["b"], h["c"], h["d"])
    beh, pers = test_tuple_behavior(*key)
    # squarefree part of D
    D = h["D"]; sf = abs(D); sqf = 1
    p = 2
    while p*p <= sf:
        while sf % (p*p) == 0: sf //= p*p; sqf *= p
        p += 1
    if D < 0: sf = -sf
    rec = (key, h["r"], h["k"], h["A"], h["B"], h["C"], h["D"], sf, h["s"], beh, pers)
    if beh == "LOCK": lock_irrat.append(rec)
    else: div_irrat.append(rec)

print(f"\n--- CLASS (ii): GLOBALLY LOCKED TUPLES WITH QUADRATIC-IRRATIONAL Z_2\\Q RAYS ({len(lock_irrat)} hits) ---")
for rec in lock_irrat:
    key, r, k, A, B, C, D, sf, s, beh, pers = rec
    print(f"  {str(key):16s} w=1^{r}0^{k} | {A}L^2+({B})L+({C})=0 | D={D} (sf={sf}) | repel=2^{s} | P={pers}")

print(f"\n--- MIXED/DIV TUPLES WITH QUADRATIC-IRRATIONAL 1-BLOCK RAY (sample 10 of {len(div_irrat)}) ---")
for rec in div_irrat[:10]:
    key, r, k, A, B, C, D, sf, s, beh, pers = rec
    print(f"  {str(key):16s} w=1^{r}0^{k} | {A}L^2+({B})L+({C})=0 | D={D} (sf={sf}) | repel=2^{s} | {beh}")

print(f"\n--- CLASS (i): EXPLICIT EXACT RATIONAL DIVERGENT INTEGER WITNESSES (sample 15 of {len(hits_rat_div)}) ---")
# Prioritize tuples where a,b,c,d != 0 and |lam| > 1 is an EXACT integer!
int_div = [h for h in hits_rat_div if h["lam_exact"].denominator == 1 and h["a"]!=0 and h["b"]!=0 and h["c"]!=0 and h["d"]!=0]
print(f"  (with all a,b,c,d!=0 and integer |lam|>1: {len(int_div)} rays)")
for h in int_div[:15]:
    iv1, iv0, lam = h["rat_vec"]
    print(f"  ({h['a']:2d},{h['b']:2d},{h['c']:2d},{h['d']:2d}) w=1^{h['r']}0^{h['k']} | {h['A']}L^2+({h['B']})L+({h['C']})=0 | D={h['D']}={math.isqrt(h['D'])}^2 | lam={lam} | seed=(0,{iv1},{iv0})")

print(f"\n--- CLASS (iii): RATIONAL PERIODIC/UNIT INTEGER RAYS (sample 10 of {len(hits_rat_per)}) ---")
for h in [x for x in hits_rat_per if x["a"]!=0 and x["b"]!=0 and x["c"]!=0 and x["d"]!=0][:10]:
    iv1, iv0, lam = h["rat_vec"]
    beh, pers = test_tuple_behavior(h["a"], h["b"], h["c"], h["d"])
    print(f"  ({h['a']:2d},{h['b']:2d},{h['c']:2d},{h['d']:2d}) w=1^{h['r']}0^{h['k']} | D={h['D']}={math.isqrt(h['D'])}^2 | lam={lam} | seed=(0,{iv1},{iv0}) | {beh} P={pers}")
