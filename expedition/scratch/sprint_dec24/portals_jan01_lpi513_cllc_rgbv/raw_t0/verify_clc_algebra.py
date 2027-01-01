#!/usr/bin/env python3
"""
Independent exact verification (int arithmetic only, 0 bare asserts) of the
checkable algebraic claims in TPColor/categorical-local-langlands-conjecture:
  - preprints/Integral CLLC preprint.pdf (PGL2 counterexample at l=2)
  - PGL2_counterexample/PGL2AtTwo.lean (Lean 4.33.1, mathlib 0df444a)
Every check prints PASS/FAIL and the script exits nonzero if any check fails.
No floats anywhere. Polynomials over GF(2) are dicts {monomial_tuple: coeff}.
"""
import sys
from itertools import product

FAILS = []

def check(name, cond, detail=""):
    print(("PASS" if cond else "FAIL"), name, detail)
    if not cond:
        FAILS.append(name)

# ---------- GF(2) polynomial arithmetic: dict monomial(exponent tuple) -> 0/1 ----------
def p_add(p, q):
    r = dict(p)
    for m, c in q.items():
        r[m] = r.get(m, 0) ^ c
        if r[m] == 0:
            del r[m]
    return r

def p_mul(p, q):
    r = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            r[m] = r.get(m, 0) ^ (c1 & c2)
            if r[m] == 0:
                del r[m]
    return r

def p_scale(p, s):
    return {m: c & s for m, c in p.items() if c & s} if s else {}

def p_pow(p, n):
    if not p:
        return {}
    nvars = len(next(iter(p)))
    r = {tuple(0 for _ in range(nvars)): 1}
    for _ in range(n):
        r = p_mul(r, p)
    return r

def var(i, n):
    return {tuple(1 if j == i else 0 for j in range(n)): 1}

def const(c, n):
    return {tuple(0 for _ in range(n)): c & 1} if c & 1 else {}

ZERO = {}
def p_sub(p, q):  # char 2: same as add
    return p_add(p, q)

# ---------- C1: ord_5(2) = 4, so Z_2[zeta5]/2 = F_16 ----------
ord5 = next(k for k in range(1, 20) if pow(2, k, 5) == 1)
check("C1 ord_5(2)=4 => R/2R = F_16", ord5 == 4, f"(ord={ord5}, 2^4 mod 5 = {pow(2,4,5)})")

# ---------- C2: (1 + 2(z + z^-1))^2 = 5 in Z[zeta]/(Phi_5), exact int arithmetic ----------
# basis 1, z, z^2, z^3 ; z^4 = -(1+z+z^2+z^3)
def zmul(u, v):
    # u,v: lists of 4 ints (coeffs of 1,z,z^2,z^3); reduce z^4 = -1-z-z^2-z^3
    tmp = [0] * 7
    for i in range(4):
        for j in range(4):
            tmp[i + j] += u[i] * v[j]
    # reduce degrees >= 4 using z^4 = -(1+z+z^2+z^3), z^5 = z*z^4 etc.
    for d in range(6, 3, -1):
        c = tmp[d]
        if c:
            # z^d = z^(d-4) * z^4 = -z^(d-4)*(1+z+z^2+z^3)
            for e in range(4):
                tmp[d - 4 + e] -= c
            tmp[d] = 0
    return tmp[:4]

one = [1, 0, 0, 0]
z = [0, 1, 0, 0]
zinv = [0, 0, 0, 1]  # z^-1 = z^4 = -(1+z+z^2+z^3)?? NO: z^4 = z^-1 since z^5=1
# z^-1 = z^4; and z^4 = -(1+z+z^2+z^3) in the quotient. Use z^4 directly:
z4 = [0, 0, 0, 0]
# compute z^4 by multiplication:
zz = zmul(z, z); zzz = zmul(zz, z); z4 = zmul(zzz, z)
# z4 should equal -(1+z+z^2+z^3) = [-1,-1,-1,-1]
check("C2a z^4 = -(1+z+z^2+z^3) in Z[z]/(Phi5)", z4 == [-1, -1, -1, -1], f"z4={z4}")
zinv = z4  # z^-1 = z^4
s = [2 * (z[i] + zinv[i]) for i in range(4)]
s[0] += 1  # s = 1 + 2(z + z^-1), the 1 goes in the constant component ONLY
s2 = zmul(s, s)
check("C2b (1+2(z+z^-1))^2 = 5 in Z[z]/(Phi5)", s2 == [5, 0, 0, 0], f"s^2={s2}")
# also verify 5 is a unit in Z_2 (odd) => 5 in R^×
check("C2c 5 odd => 5 in Z_2^x subset R^x", 5 % 2 == 1)

# ---------- C3: ad_e / ad_f identities in char 2 (any a,b,c,d; adjugate, not inverse) ----------
# M = [[a,b],[c,d]], E12 = [[0,1],[0,0]], adj(M) = [[d,-b],[-c,a]] = [[d,b],[c,a]] in char 2
# claim: M*E12*adj(M) = a^2*E12 + c^2*E21 + a*c*I  (mod 2)
N = 4
a, b, c, d = var(0, N), var(1, N), var(2, N), var(3, N)
I2 = [[const(1, N), ZERO], [ZERO, const(1, N)]]
E12 = [[ZERO, const(1, N)], [ZERO, ZERO]]
E21 = [[ZERO, ZERO], [const(1, N), ZERO]]
M = [[a, b], [c, d]]
ADJ = [[d, b], [c, a]]  # char 2: -b = b, -c = c

def matmul(X, Y):
    return [[p_add(p_mul(X[i][0], Y[0][j]), p_mul(X[i][1], Y[1][j])) for j in range(2)] for i in range(2)]

def matadd(X, Y):
    return [[p_add(X[i][j], Y[i][j]) for j in range(2)] for i in range(2)]

def matscale(X, s):
    return [[p_mul(X[i][j], s) for j in range(2)] for i in range(2)]

lhs = matmul(matmul(M, E12), ADJ)
rhs = matadd(matadd(matscale(E12, p_pow(a, 2)), matscale(E21, p_pow(c, 2))), matscale(I2, p_mul(a, c)))
check("C3a ad_e: M*E12*adj(M) = a^2 E12 + c^2 E21 + ac I (char 2, symbolic)", lhs == rhs)

lhsf = matmul(matmul(M, E21), ADJ)
rhsf = matadd(matadd(matscale(E12, p_pow(b, 2)), matscale(E21, p_pow(d, 2))), matscale(I2, p_mul(b, d)))
check("C3b ad_f: M*E21*adj(M) = b^2 E12 + d^2 E21 + bd I (char 2, symbolic)", lhsf == rhsf)

# ---------- C4: trace_zero_iff_nilpotent identity ----------
# claim: (M - cI)^2 = tr(M)*M + (det(M) + c^2)*I in char 2 (symbolic, c a 5th variable)
N5 = 5
a5, b5, c5, d5, cc = var(0, N5), var(1, N5), var(2, N5), var(3, N5), var(4, N5)
M5 = [[a5, b5], [c5, d5]]
I5 = [[const(1, N5), ZERO], [ZERO, const(1, N5)]]
Mc = matadd(M5, matscale(I5, cc))  # M - cI = M + cI in char 2
sq = matmul(Mc, Mc)
trM = p_add(a5, d5)
detM = p_add(p_mul(a5, d5), p_mul(b5, c5))  # char 2: ad - bc = ad + bc
rhs4 = matadd(matscale(M5, trM), matscale(I5, p_add(detM, p_pow(cc, 2))))
check("C4 (M-cI)^2 = tr(M) M + (det M + c^2) I (char 2, symbolic)", sq == rhs4,
      "=> tr M = 0 & c^2 = det M gives (M-cI)^2 = 0; converse: nilpotent => trace 0 => tr M = 2c = 0")

# ---------- C5: (U^r - 1)^4 = U^(4r) - 1 in char 2 (2x2 matrices, symbolic entries) ----------
for r in (1, 2, 3):
    # U symbolic 2x2 over GF(2)[u00,u01,u10,u11]
    Nu = 4
    u00, u01, u10, u11 = var(0, Nu), var(1, Nu), var(2, Nu), var(3, Nu)
    U = [[u00, u01], [u10, u11]]
    Id = [[const(1, Nu), ZERO], [ZERO, const(1, Nu)]]
    def mpow(X, n):
        R = [[const(1, Nu), ZERO], [ZERO, const(1, Nu)]]
        for _ in range(n):
            R = matmul(R, X)
        return R
    Ur = mpow(U, r)
    W = matadd(Ur, Id)  # U^r - 1 = U^r + 1 char 2
    W4 = matmul(matmul(W, W), matmul(W, W))
    U4r = mpow(U, 4 * r)
    rhs5 = matadd(U4r, Id)  # U^{4r} - 1
    check(f"C5 r={r}: (U^r-1)^4 = U^(4r)-1 in char 2 (symbolic 2x2)", W4 == rhs5)

# ---------- C6: z cocycle condition on all of SL2(GF(2)) and SL2(GF(4)) ----------
# z(g) = ab*X0 + cd*X1 (values in degree-1 forms in X0=x^2, X1=y^2)
# act(g): X0 -> a^2 X0 + c^2 X1 ; X1 -> b^2 X0 + d^2 X1
# cocycle: z(gh) = z(g) + act(g)(z(h))
def gf4_mul(x, y):
    # GF(4) = GF(2)[t]/(t^2+t+1); elements 0,1,t,t+1 as ints 0..3 (bits: lo=const, hi=t)
    def bits(v):
        return (v & 1, (v >> 1) & 1)
    def unbits(lo, hi):
        return lo | (hi << 1)
    x0, x1 = bits(x); y0, y1 = bits(y)
    # (x0 + x1 t)(y0 + y1 t) = x0y0 + (x0y1+x1y0) t + x1y1 t^2 ; t^2 = t+1
    lo = x0 * y0 ^ x1 * y1
    hi = x0 * y1 ^ x1 * y0 ^ x1 * y1
    return unbits(lo & 1, hi & 1)

def gf4_pow(x, n):
    r = 1
    for _ in range(n):
        r = gf4_mul(r, x)
    return r

def sl2_elements(field_mul, field_pow, elems):
    out = []
    for a in elems:
        for b in elems:
            for c in elems:
                for d in elems:
                    det = field_mul(a, d) ^ field_mul(b, c)  # char 2
                    if det == 1:
                        out.append((a, b, c, d))
    return out

def z_val(g, fmul):
    a, b, c, d = g
    return (fmul(a, b), fmul(c, d))  # coeffs of X0, X1

def act_on(g, v, fmul, fpow):
    # v = (v0, v1) coeffs of X0, X1; act(g) X0 = a^2 X0 + c^2 X1, X1 = b^2 X0 + d^2 X1
    a, b, c, d = g
    v0, v1 = v
    return (fmul(fpow(a, 2), v0) ^ fmul(fpow(b, 2), v1),
            fmul(fpow(c, 2), v0) ^ fmul(fpow(d, 2), v1))

def gmul(g, h, fmul):
    a, b, c, d = g; e, f, gg, hh = h
    return (fmul(a, e) ^ fmul(b, gg), fmul(a, f) ^ fmul(b, hh),
            fmul(c, e) ^ fmul(d, gg), fmul(c, f) ^ fmul(d, hh))

# GF(2)
ids2 = [0, 1]
SL2_F2 = sl2_elements(lambda x, y: x & y, lambda x, n: x if n else 1, ids2)
ok = True
for g in SL2_F2:
    for h in SL2_F2:
        gh = gmul(g, h, lambda x, y: x & y)
        lhs = z_val(gh, lambda x, y: x & y)
        zg = z_val(g, lambda x, y: x & y)
        zh = z_val(h, lambda x, y: x & y)
        agzh = act_on(g, zh, lambda x, y: x & y, lambda x, n: x if n else 1)
        if lhs != (zg[0] ^ agzh[0], zg[1] ^ agzh[1]):
            ok = False
check("C6a z cocycle on all 36 pairs of SL2(GF(2)) (|SL2(F2)|=6)", ok and len(SL2_F2) == 6,
      f"|SL2(F2)|={len(SL2_F2)}")

# GF(4)
ids4 = [0, 1, 2, 3]
SL2_F4 = sl2_elements(gf4_mul, gf4_pow, ids4)
ok = True
cnt = 0
for g in SL2_F4:
    for h in SL2_F4:
        cnt += 1
        gh = gmul(g, h, gf4_mul)
        lhs = z_val(gh, gf4_mul)
        zg = z_val(g, gf4_mul)
        zh = z_val(h, gf4_mul)
        agzh = act_on(g, zh, gf4_mul, gf4_pow)
        if lhs != (zg[0] ^ agzh[0], zg[1] ^ agzh[1]):
            ok = False
check("C6b z cocycle on all pairs of SL2(GF(4)) (|SL2(F4)|=60)", ok and len(SL2_F4) == 60,
      f"|SL2(F4)|={len(SL2_F4)}, pairs tested={cnt}")

# ---------- C7: non-coboundary of z in H^1 via square-zero test point (dual numbers) ----------
# R = GF(2)[b]/(b^2). g = uni(b) = [[1,b],[0,1]]. b^2 = 0 => act(g) = id on everything.
# z(uni b) = 1*b*X0 + 0*1*X1 = b*X0 != 0.
# A 0-cochain m = (m0, m1) with CONSTANT coefficients (in k) gives coboundary
# dz(g) = act(g)(m) - m = 0 at this test point, but z(g) = b*X0 != 0. Contradiction.
# Exact check with dual numbers over GF(2): elements (lo, hi) = lo + hi*b, b^2=0.
def d_add(x, y): return (x[0] ^ y[0], x[1] ^ y[1])
def d_mul(x, y): return (x[0] & y[0], (x[0] & y[1]) ^ (x[1] & y[0]))
B = (0, 1)  # the dual number b
g_uni = ((1, 0), B, (0, 0), (1, 0))  # a=1, b=B, c=0, d=1
# act(uni B) on X0: a^2 X0 + c^2 X1 = 1*X0 + 0 = X0 ; on X1: b^2 X0 + d^2 X1 = 0 + 1*X1 = X1
act_X0 = (d_mul(g_uni[0], g_uni[0]), d_mul(g_uni[2], g_uni[2]))
act_X1 = (d_mul(g_uni[1], g_uni[1]), d_mul(g_uni[3], g_uni[3]))
check("C7a act(uni b) = id when b^2=0 (dual numbers, exact)",
      act_X0 == ((1, 0), (0, 0)) and act_X1 == ((0, 0), (1, 0)), f"act_X0={act_X0} act_X1={act_X1}")
z_uni = (d_mul(g_uni[0], g_uni[1]), d_mul(g_uni[2], g_uni[3]))  # ab, cd
check("C7b z(uni b) = b*X0 != 0", z_uni == (B, (0, 0)) and z_uni != ((0, 0), (0, 0)), f"z={z_uni}")
# coboundary from constant m=(m0,m1) in k=GF(2): act(g)(m)-m = 0 since act=id
coboundary_zero = True
for m0 in (0, 1):
    for m1 in (0, 1):
        # act(g)(m) - m with act = id => 0
        v = ((m0, 0), (m1, 0))
        agv = (d_add(d_mul(act_X0[0], v[0]), d_mul(act_X1[0], v[1])),
               d_add(d_mul(act_X0[1], v[0]), d_mul(act_X1[1], v[1])))
        diff = (d_add(agv[0], v[0]), d_add(agv[1], v[1]))
        if diff != ((0, 0), (0, 0)):
            coboundary_zero = False
check("C7c every constant-coefficient coboundary vanishes at the test point, but z does not"
      " => z is NOT a coboundary => H^1(SL2, V^(1)) != 0 in char 2", coboundary_zero)

# ---------- C8: zCup_uni: z^n at unipotents with b_i^2=0 equals (prod b_i) X0^n ----------
# n=2 exact check with two independent dual numbers b1,b2 (b1^2=b2^2=0, b1*b2 != 0)
# ring GF(2)[b1,b2]/(b1^2,b2^2): element = int bitmask over basis {1,b1,b2,b1b2}
def q_mul(x, y):
    # basis indices: 0=1, 1=b1, 2=b2, 3=b1b2
    table = [[0, 1, 2, 3], [1, 0, 3, 0], [2, 3, 0, 0], [3, 0, 0, 0]]
    # multiply basis elements: b1*b1=0, b2*b2=0, b1*b2=b1b2
    basis_mul = {(0, 0): 0, (0, 1): 1, (0, 2): 2, (0, 3): 3,
                 (1, 0): 1, (1, 1): -1, (1, 2): 3, (1, 3): -1,
                 (2, 0): 2, (2, 1): 3, (2, 2): -1, (2, 3): -1,
                 (3, 0): 3, (3, 1): -1, (3, 2): -1, (3, 3): -1}
    res = 0
    for i in range(4):
        if (x >> i) & 1:
            for j in range(4):
                if (y >> j) & 1:
                    m = basis_mul[(i, j)]
                    if m >= 0:
                        res ^= (1 << m)
    return res
b1, b2 = 1 << 1, 1 << 2
# zCup 2 (g0,g1) = z(g0) * act(g0)(z(g1)); with g_i = uni(b_i), act = id:
# z(uni b1) = b1 X0, z(uni b2) = b2 X0 => zCup2 = b1*b2 * X0^2
zcup2_coeff = q_mul(b1, b2)
check("C8 zCup_2 at (uni b1, uni b2) = (b1 b2) X0^2 with b1b2 != 0 (exact quotient ring)",
      zcup2_coeff == (1 << 3), f"coeff bitmask={zcup2_coeff:04b} (expect 1000 = b1b2)")

print()
if FAILS:
    print("RESULT:", len(FAILS), "FAILURES:", FAILS)
    sys.exit(1)
print("RESULT: ALL CHECKS PASSED (exact int/GF(2) arithmetic, 0 bare asserts)")
sys.exit(0)
