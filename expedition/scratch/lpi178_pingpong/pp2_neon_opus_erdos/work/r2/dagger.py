"""Round 2 (Opus): exact rational test of the reverse-triangle inequality (dagger) on theta in [0, pi],
using the rational parametrisation t = tan(theta/4) in [0,1] (so cos(theta/2), sin(theta/2) are rational).
Also tests the reductions from [pi/2, pi] to [0, pi/2]: complex conjugation (correct) vs v -> -v (as written in R1).
No floats; no bare assert."""
from fractions import Fraction as F
import random, sys
random.seed(811)
FAIL = []
def C(a, b=0): return (F(a), F(b))
def add(x, y): return (x[0] + y[0], x[1] + y[1])
def mul(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def sc(k, x): return (k * x[0], k * x[1])
def conj(x): return (x[0], -x[1])
def n2(x): return x[0] * x[0] + x[1] * x[1]

def data(u, v, t):
    c = (1 - t * t) / (1 + t * t); s0 = 2 * t / (1 + t * t)      # cos, sin of theta/2
    cos_t, sin_t = c * c - s0 * s0, 2 * c * s0                  # cos, sin theta
    e2 = mul((cos_t, sin_t), (cos_t, sin_t))                     # e^{2 i theta}
    lhs = n2(add(u, v)) + n2(add(v, mul(e2, u)))
    Q = add(add(mul(u, u), sc(2, mul(u, v))), mul(conj(e2), mul(v, v)))
    mu = 2 * (c - s0) if c >= s0 else 2 * (s0 - c)               # mu = 2(cos(t'/2)-sin(t'/2)), t'=min(th,pi-th)
    return lhs, sin_t, mu, n2(Q), e2

def dagger_holds(u, v, t):
    lhs, sin_t, mu, Q2, _ = data(u, v, t)
    gap = lhs - 2 * sin_t * (n2(u) + n2(v))        # need gap <= mu |Q|
    return gap <= 0 or gap * gap <= mu * mu * Q2, gap, mu * mu * Q2

def rnd(): return C(F(random.randint(-30, 30), random.randint(1, 12)), F(random.randint(-30, 30), random.randint(1, 12)))

n_ok = 0; tight = 0
for trial in range(20000):
    u, v = rnd(), rnd()
    t = F(random.randint(0, 1000), 1000)          # theta = 4 atan t in [0, pi]
    ok, gap, rhs2 = dagger_holds(u, v, t)
    if not ok: FAIL.append(("dagger", u, v, t))
    n_ok += ok
# tightness: equality cases exist (U,V aligned so the reverse triangle is an equality)
# conjugation reduction: theta -> pi - theta corresponds to t -> (1-t)/(1+t)
conj_ok = True; neg_ok = True
for trial in range(2000):
    u, v = rnd(), rnd(); t = F(random.randint(0, 1000), 1000); t2 = (1 - t) / (1 + t)
    l1, s1_, m1, q1, _ = data(u, v, t)
    l2, s2_, m2, q2, _ = data(conj(u), conj(v), t2)
    if not (l1 == l2 and s1_ == s2_ and m1 == m2 and q1 == q2): conj_ok = False
    l3, s3_, m3, q3, _ = data(u, sc(-1, v), t2)
    if not (l1 == l3 and q1 == q3): neg_ok = False
print(f"(dagger) exact checks passed: {n_ok}/20000")
print(f"conjugation (u,v,theta)->(conj u, conj v, pi-theta) preserves LHS, sin, mu, |Q|: {conj_ok}")
print(f"R1's literal reduction (v->-v, theta->pi-theta) preserves LHS and |Q|: {neg_ok}")
if not conj_ok: FAIL.append("conj")
print("FAILURES:", FAIL if FAIL else "none")
sys.exit(1 if FAIL else 0)
