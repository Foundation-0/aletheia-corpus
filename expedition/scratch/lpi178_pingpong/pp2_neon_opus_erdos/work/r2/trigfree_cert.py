"""Round 2 (Opus): exact certificate for the TRIG-FREE version of Lemma 3.
(1) Polynomial identity replacing the half-angle proof of (dagger): for C^2+S^2=1, z=(C+iS)^2,
      G := |u+v|^2 + |v+z u|^2 - 2S(|u|^2+|v|^2),   Q := u^2 + 2uv + conj(z) v^2,
      4(1-S)|Q|^2 - G^2 = 4 S (1-S) (|u|^2 - |v|^2 + 2(C Im(u conj v) + S Re(u conj v)))^2.
    Hence for 0<=S<=1:  G <= 2 sqrt(1-S) |Q|   (no half angles, no reduction for theta>pi/2).
(2) Weight majorant: 4/3 - (7/9)Re z - (1/9)Re z^2 - 2S = (2/9)(2S-1)^2 (S+2)(1-S)  (Re z = 1-2S^2).
(3) Final inequalities for all q>=16 (s1=1, alpha=4/3, beta=2-4/m) and q>=10 (s1=m/2, alpha=1, beta=2-4/m):
    shown by positivity of all coefficients of P(q0+k) in k.
No floats, no bare assert."""
from fractions import Fraction as F
import random, sys
random.seed(8110)
FAIL = []
def cmul(x, y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
def cadd(*xs): return (sum(x[0] for x in xs), sum(x[1] for x in xs))
def conj(x): return (x[0], -x[1])
def n2(x): return x[0]*x[0]+x[1]*x[1]
def sc(k, x): return (k*x[0], k*x[1])
def rq(): return F(random.randint(-40, 40), random.randint(1, 15))

# (1)
n = 0
for _ in range(20000):
    u, v = (rq(), rq()), (rq(), rq())
    t = rq()
    C, S = (1 - t*t)/(1 + t*t), 2*t/(1 + t*t)          # any point on the unit circle (S may be negative too)
    z = cmul((C, S), (C, S))
    G = n2(cadd(u, v)) + n2(cadd(v, cmul(z, u))) - 2*S*(n2(u) + n2(v))
    Q = cadd(cmul(u, u), sc(2, cmul(u, v)), cmul(conj(z), cmul(v, v)))
    w = cmul(u, conj(v))
    rhs = 4*S*(1 - S)*(n2(u) - n2(v) + 2*(C*w[1] + S*w[0]))**2
    if 4*(1 - S)*n2(Q) - G*G != rhs:
        FAIL.append(("identity1", u, v, t))
    else:
        n += 1
print(f"(1) polynomial identity for (dagger): {n}/20000 exact matches")

# polynomial helpers (coefficient lists, index = degree)
def padd(p, q):
    r = [F(0)]*max(len(p), len(q))
    for i, c in enumerate(p): r[i] += c
    for i, c in enumerate(q): r[i] += c
    return r
def pmul(p, q):
    r = [F(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q): r[i+j] += a*b
    return r
def psc(k, p): return [k*c for c in p]
def peq(p, q):
    d = padd(p, psc(-1, q)); return all(c == 0 for c in d)
def pshift(p, a):
    # p(a + k) as polynomial in k
    r = [F(0)]
    for c in reversed(p):
        r = padd(pmul(r, [F(a), F(1)]), [c])
    return r

# (2) in variable S
ReZ = [F(1), F(0), F(-2)]                       # 1 - 2S^2
ReZ2 = padd(psc(2, pmul(ReZ, ReZ)), [F(-1)])    # 2(Re z)^2 - 1
W = padd(padd([F(4, 3)], psc(F(-7, 9), ReZ)), psc(F(-1, 9), ReZ2))
lhs2 = padd(W, [F(0), F(-2)])
rhs2 = psc(F(2, 9), pmul(pmul(pmul([F(-1), F(2)], [F(-1), F(2)]), [F(2), F(1)]), [F(1), F(-1)]))
ok2 = peq(lhs2, rhs2)
print("(2) W - 2S = (2/9)(2S-1)^2(S+2)(1-S):", ok2, "  W(S=0) =", W[0])
if not ok2: FAIL.append("identity2")

# (3) polynomials whose positivity for q>=q0 is equivalent to L>0 and L^2>R^2 (derivation in ROUND2_OPUS.md)
q = [F(0), F(1)]
def P(*fs):
    r = [F(1)]
    for f in fs: r = pmul(r, f)
    return r
qm1, qm2, qm5, qm6, qm7, qm4 = [F(-1), F(1)], [F(-2), F(1)], [F(-5), F(1)], [F(-6), F(1)], [F(-7), F(1)], [F(-4), F(1)]
A = [F(-4), F(-1), F(1)]; Bq = [F(-4), F(1), F(1)]            # q^2-q-4, q^2+q-4
polys = {
  # s1=1 (alpha=4/3), eps=0: 2 q^3 (q-7)^2 - 9 (q^2-q-4)(q^2+q-4) > 0 ; L>0 iff q>7
  "3b eps0": (padd(psc(2, P(q, q, q, qm7, qm7)), psc(-9, P(A, Bq))), 16),
  # s1=1, eps=1: 2 (q-1)^2 (q-6)^2 - 9 (q^2-q-4)(q-2) > 0 ; L>0 iff q>6
  "3b eps1": (padd(psc(2, P(qm1, qm1, qm6, qm6)), psc(-9, P(A, qm2))), 16),
  # s1=m/2 (alpha=1), eps=0: q^3 (q-5)^2 - 2 (q^2-q-4)(q^2+q-4) > 0 ; L>0 iff q>5
  "3a eps0": (padd(P(q, q, q, qm5, qm5), psc(-2, P(A, Bq))), 10),
  # s1=m/2, eps=1: (q-1)^2 (q-4)^2 - 2 (q^2-q-4)(q-2) > 0
  "3a eps1": (padd(P(qm1, qm1, qm4, qm4), psc(-2, P(A, qm2))), 10),
}
for name, (p, q0) in polys.items():
    sh = pshift(p, q0)
    allpos = all(c >= 0 for c in sh) and sh[0] > 0
    print(f"(3) {name}: P({q0}+k) coefficients {[str(c) for c in sh]} all >= 0, const > 0: {allpos}")
    if not allpos: FAIL.append(name)

# (3') direct exact check of the original (unsimplified) inequality for 16<=q<=4000 / q in {12,13}, cross-checking the algebra
def direct(qq, alpha, two_minus):
    m = qq*(qq-1)//2
    for eps in (0, 1):
        s = qq - eps
        L = (2 - alpha)*s - F(2*s*s, m)
        R2 = (2 - F(4, m))*(s + 4*(1 - eps) - F(s*s, m))
        if not (L > 0 and L*L > R2): return False
    return True
bad = [qq for qq in range(16, 4001) if qq % 4 in (0, 1) and not direct(qq, F(4, 3), True)]
bad += [qq for qq in (12, 13) if not direct(qq, F(1), True)]
print("(3') direct exact check q in {12,13} (alpha=1) and 16..4000 (alpha=4/3):", "ok" if not bad else bad)
if bad: FAIL.append(("direct", bad))
print("trig-free cutoffs: alpha=4/3 fails at", [qq for qq in range(4, 16) if qq % 4 in (0, 1) and not direct(qq, F(4, 3), True)],
      "| alpha=1 fails at", [qq for qq in range(4, 16) if not direct(qq, F(1), True)])
print("FAILURES:", FAIL[:5] if FAIL else "none")
sys.exit(1 if FAIL else 0)
