#!/usr/bin/env python3
"""M3 exact probes on nicholasbulka.com absolute-shtuka / GR claims.
Pure stdlib: Fraction (exact rationals), decimal (50-digit), cmath."""
from fractions import Fraction as F
from decimal import Decimal, getcontext
import cmath, math, json
getcontext().prec = 50
D = Decimal
results = {}

def ln(x): return D(x).ln()
def expd(x): return D(x).exp()

# ---------- primes ----------
def primes_upto(n):
    sieve = [True]*(n+1); sieve[0]=sieve[1]=False
    for i in range(2,int(n**0.5)+1):
        if sieve[i]:
            for j in range(i*i,n+1,i): sieve[j]=False
    return [i for i,v in enumerate(sieve) if v]
P = primes_upto(200000)
PSMALL = primes_upto(2000)

# ---------- Lambert W branch -1 (real, W <= -1) via Newton ----------
def Wm1(x):  # x in (-1/e, 0)
    x = D(x)
    # initial guess: ln(-x) - ln(-ln(-x))
    L1 = (-x).ln(); L2 = (-L1).ln()
    w = L1 - L2
    if w > -1: w = D(-1) - D('0.1')
    for _ in range(200):
        ew = w.exp()
        f = w*ew - x
        fp = ew*(w+1)
        w = w - f/fp
    return w

# ---------- Probe 1: fixed points of exp: e^z = z, table values ----------
def fixed_point_exp(k):
    # solve e^z = z near z0 = ln(2 pi k) + i(2 pi k + pi/2), k>=1; k=0 special
    if k == 0:
        z = complex(0.3, 1.3)
    else:
        z = complex(math.log(2*math.pi*k), 2*math.pi*k + math.pi/2)
    for _ in range(300):
        f = cmath.exp(z) - z
        fp = cmath.exp(z) - 1
        z = z - f/fp
    return z

fps = [fixed_point_exp(k) for k in range(5)]
results['fixed_points_e^z=z'] = [[round(z.real,6), round(z.imag,6)] for z in fps]
results['fixed_point_residuals'] = [float(abs(cmath.exp(z)-z)) for z in fps]
# table claims: 0.3181+1.3372i, 2.0623+7.5886i, 2.6532+13.9492i, 3.0202+20.2725i
table = [(0.3181,1.3372),(2.0623,7.5886),(2.6532,13.9492),(3.0202,20.2725)]
results['table_match'] = [ (round(fps[i].real,4)==table[i][0] and round(fps[i].imag,4)==table[i][1]) for i in range(4)]
# |z_k| = e^{Re z_k} and 1/|z_k| contraction factors vs table (1.3746/0.7275, 7.8639/0.1272, 14.1993/0.0704, 20.4962/0.0488)
results['modulus_eq_exp_re'] = [float(abs(abs(z) - math.exp(z.real))) for z in fps[:4]]
results['inv_modulus'] = [round(1/abs(z),4) for z in fps[:4]]
results['table_inv_modulus'] = [0.7275,0.1272,0.0704,0.0488]

# ---------- Probe 2: asymptotics z_m ~ ln(2 pi m) + 2 pi i (m + 1/4) ----------
async_rows = []
for m in range(1,7):
    z = fixed_point_exp(m)  # e^z=z corresponds to integer time m? check: z = log z + 2 pi i m
    # verify which m: z - log(z) should be 2 pi i m
    val = z - cmath.log(z)
    m_eff = val.imag/(2*math.pi)
    approx = complex(math.log(2*math.pi*m), 2*math.pi*(m+0.25))
    async_rows.append({'m':m,'m_eff':round(m_eff,4),'z':[round(z.real,4),round(z.imag,4)],
                       'approx':[round(approx.real,4),round(approx.imag,4)],
                       'err':round(abs(z-approx),4),'lnm/m':round(math.log(m)/m,4)})
results['asymptotic_z_m'] = async_rows

# ---------- Probe 3: g(nw)/g(w) equality locus ----------
def g(w): return cmath.exp(w)/w
ok = True
for n in [2,3,5,7,11]:
    for k in range(-2,3):
        w = (math.log(n) + 2j*math.pi*k)/(n-1)
        if abs(g(n*w)/g(w) - 1) > 1e-9: ok = False
    # and a random point NOT on locus:
    w = complex(0.37, 0.91)
    if abs(g(n*w)/g(w) - 1) < 1e-6: ok = False
results['g_taun_eq_g_locus_exact'] = ok
# real point w_n = ln n/(n-1): g(n w_n) = g(w_n)
results['g_real_locus'] = all(abs(g(n*(math.log(n)/(n-1)))/g(math.log(n)/(n-1)) - 1) < 1e-12 for n in [2,3,5,7,11,13])

# ---------- Probe 4: Lambert W prime "decoding" tautology ----------
# claim: p = -W_{-1}(-w e^{-w})/w for w = ln p/(p-1). Test primes AND composites/reals.
dec = []
for t in [2,3,4,5,6,7,8,9,10,12,2.5,100,1000]:
    tD = D(str(t))
    w = tD.ln()/(tD-1)
    arg = -w*(-w).exp()
    rec = -Wm1(arg)/w
    dec.append({'t':t,'w':float(w),'recovered':float(rec),'match':abs(float(rec)-t)<1e-20})
results['lambert_decode_all_reals'] = dec
results['lambert_decode_tautology'] = all(r['match'] for r in dec)

# k=2 decode: N_2(u) = sqrt(-W_{-1}(-2u e^{-2u})/(2u)), u = ln p/(p^2-1) -> p ; test composites too
dec2 = []
for t in [2,3,4,5,6,9,2.5,10]:
    tD = D(str(t))
    u = tD.ln()/(tD*tD-1)
    v = 2*u
    arg = -v*(-v).exp()
    rec2 = -Wm1(arg)/v   # should equal t^2
    dec2.append({'t':t,'N2_squared':float(rec2),'t_squared':t*t,'match':abs(float(rec2)-t*t)<1e-15})
results['lambert_decode_k2'] = dec2
results['lambert_decode_k2_tautology'] = all(r['match'] for r in dec2)

# ---------- Probe 5: C(1) = sum_p ln p/(p-1)^2 ----------
s = D(0)
for p in P:
    pD = D(p)
    s += pD.ln()/((pD-1)**2)
# tail bound: sum_{p>x} ln p/(p-1)^2 < sum_{n>x} ln n/(n-1)^2 ~ integral
x = D(P[-1])
tail_ub = (x.ln()/(x-1) + D(1)/(x-1))  # rough integral bound int ln t/(t-1)^2 dt = ln(x)/(x-1)+... use simple bound
results['C1_partial'] = float(s)
results['C1_claim'] = 1.22697
results['C1_lean_bounds'] = [1.21, 1.265]
results['C1_in_lean_bounds'] = bool(D('1.21') < s < D('1.265'))

# ---------- Probe 6: Dirichlet series factorization at s=2 (exact zeta(2)=pi^2/6) ----------
def f_n(n, k=1):
    # f_k(n) = sum_{p|n} v_p(n) ln p/(p^k - 1) as Decimal
    tot = D(0); m = n
    for p in PSMALL:
        if p*p > m and m > 1:
            p = m
        if m % p == 0:
            v = 0
            while m % p == 0: m //= p; v += 1
            pD = D(p)
            tot += v * pD.ln()/(pD**k - 1)
        if m == 1: break
    if m > 1:
        pD = D(m); tot += pD.ln()/(pD**k - 1)
    return tot

N = 60000
s = 2
lhs = D(0)
for n in range(1, N+1):
    lhs += f_n(n)/(D(n)**s)
# RHS: zeta(2) * C(2), C(2) = sum_p w_p/(p^2-1), w_p = ln p/(p-1)
C2 = D(0)
for p in P:
    pD = D(p)
    C2 += (pD.ln()/(pD-1))/(pD**2 - 1)
zeta2 = D(str(math.pi**2/6))
rhs = zeta2*C2
results['dirichlet_factorization_s2'] = {'lhs_partial_N60000': float(lhs), 'rhs_zeta2*C2': float(rhs),
    'rel_err': float(abs(lhs-rhs)/rhs), 'C2': float(C2)}

# chi_4 twist at s=2: beta(2) = Catalan G
def chi4(n): return [0,1,0,-1][n % 4]
lhs2 = D(0)
for n in range(1, N+1):
    c = chi4(n)
    if c: lhs2 += c*f_n(n)/(D(n)**s)
Cchi2 = D(0)
for p in P:
    pD = D(p); c = chi4(p)
    if c: Cchi2 += c*(pD.ln()/(pD-1))/(pD**2 - c)
G = D('0.91596559417721901505460351493238411077414937428167')  # Catalan
rhs2 = G*Cchi2
results['dirichlet_factorization_chi4_s2'] = {'lhs_partial': float(lhs2), 'rhs_G*Cchi2': float(rhs2),
    'rel_err': float(abs(lhs2-rhs2)/abs(rhs2)), 'Cchi2': float(Cchi2)}

# ---------- Probe 7: beta(s) first zero near 0.5+6.02i ----------
def beta(s, terms=400000):
    # alternating series with Euler acceleration (van Wijngaarden-style simple Euler transform)
    # beta(s) = sum (-1)^n (2n+1)^{-s}; use Euler transform on alternating series
    a = [ (D(2*n+1))**(-s) for n in range(0, 60) ]  # complex power via Decimal? need complex
    return None
# do complex version with cmath + Euler transform
def beta_c(s, n_terms=200):
    # Euler transformation of alternating series sum (-1)^n a_n
    a = [ (2*n+1)**(-s) for n in range(n_terms+40) ]
    # Euler transform: sum = sum_{k} (-1)^k d^k a_0 / 2^{k+1} where d = forward difference
    total = 0j
    row = a[:]
    for k in range(n_terms):
        total += ((-1)**k) * row[0] / (2**(k+1))
        row = [row[i+1]-row[i] for i in range(len(row)-1)]
        if len(row) < 2: break
    return total
scan = []
best = (None, 1e9)
t = 5.5
while t <= 6.6:
    v = abs(beta_c(complex(0.5, t)))
    scan.append((round(t,3), round(v,6)))
    if v < best[1]: best = (t, v)
    t += 0.05
results['beta_zero_scan'] = {'min_at_t': round(best[0],3), 'min_abs': best[1],
    'claim_t': 6.02, 'sample': scan[::4]}
# refine
t = best[0]-0.05
fine = []
while t <= best[0]+0.05:
    v = abs(beta_c(complex(0.5,t), 300))
    fine.append((round(t,4), v))
    t += 0.005
bt = min(fine, key=lambda x: x[1])
results['beta_zero_refined'] = {'t': bt[0], 'abs_beta': bt[1]}

# ---------- Probe 8: curve identity Re(z - log z)=0 <=> e^{2x}=x^2+y^2 ----------
okc = True
for (x,y) in [(0.5,1.2),(1.0,2.0),(-0.3,0.4),(2.0,7.0),(0.3181,1.3372)]:
    z = complex(x,y)
    lhs_c = (z - cmath.log(z)).real
    rhs_c = math.exp(2*x) - (x*x+y*y)
    # both should vanish together on the curve; check equivalence on random points:
for (x,y) in [(0.5,1.2),(1.0,2.0),(-0.3,0.4),(2.0,7.0),(0.1,0.1),(1.5,3.3)]:
    z = complex(x,y)
    a = abs((z - cmath.log(z)).real) < 1e-12
    b = abs(math.exp(2*x) - (x*x+y*y)) < 1e-9*max(1,math.exp(2*x))
    if a != b: okc = False
# and on-curve point: solve y from x: y = sqrt(e^{2x}-x^2)
for x in [0.0, 0.5, 1.0, 2.0]:
    y = math.sqrt(math.exp(2*x)-x*x)
    z = complex(x,y)
    if abs((z-cmath.log(z)).real) > 1e-12: okc = False
results['curve_identity'] = okc

# ---------- Probe 9: essential singularity of g at infinity ----------
gR = abs(g(complex(50,0))); g_iR = abs(g(complex(0,50))); g_nR = abs(g(complex(-50,0)))
results['essential_singularity_demo'] = {'|g(50)|': gR, '|g(50i)|': g_iR, '|g(-50)|': g_nR,
    'note': 'different limits along different paths to infinity => essential singularity, not a simple zero'}

# ---------- Probe 10: CM Weierstrass lemma exact polynomial check (Fraction) ----------
# polynomials in x with coefficients polynomial in c over Fraction; relations:
# wp'(t)=0 => 4c^3 - g2*c - g3 = 0 ; wp''(t)=2 => 6c^2 - g2/2 = 2 => g2 = 12c^2-4
# a1^2 = 12c. Verify (wp'^2 - a1^2 x^2)/4 == x^3 + x where wp = x + c.
# represent poly in x as dict {deg: coeff} where coeff is dict {cdeg: Fraction}
def padd(a,b):
    r = dict(a)
    for k,v in b.items(): r[k] = r.get(k, F(0)) + v
    return {k:v for k,v in r.items() if v != 0}
def pmul(a,b):
    r = {}
    for ka,va in a.items():
        for kb,vb in b.items():
            key = (ka[0]+kb[0], ka[1]+kb[1])
            r[key] = r.get(key, F(0)) + va*vb
    return {k:v for k,v in r.items() if v != 0}
def pscale(a, s):
    return {k: v*s for k,v in a.items()}
# coeff representation: (xdeg, cdeg) -> Fraction
X = {(1,0): F(1)}          # x
C = {(0,1): F(1)}          # c
ONE = {(0,0): F(1)}
def cpow(c, n):
    r = ONE
    for _ in range(n): r = pmul(r, c)
    return r
# g2 = 12c^2 - 4 ; g3 = 4c^3 - g2*c  (from 4c^3 - g2 c - g3 = 0)
g2 = padd(pscale(cpow(C,2), F(12)), pscale(ONE, F(-4)))
g3 = padd(pscale(cpow(C,3), F(4)), pscale(pmul(g2, C), F(-1)))
# wp = x + c ; wp^2, wp^3
wp = padd(X, C)
wp2 = pmul(wp, wp); wp3 = pmul(wp2, wp)
# wp'^2 = 4wp^3 - g2*wp - g3
wpprime2 = padd(pscale(wp3, F(4)), padd(pscale(pmul(g2, wp), F(-1)), pscale(g3, F(-1))))
# a1^2 x^2 = 12c * x^2
a1sq_x2 = pscale(pmul(C, pmul(X, X)), F(12))
# (wp'^2 - a1^2 x^2)/4
num = padd(wpprime2, pscale(a1sq_x2, F(-1)))
lhs_lemma = pscale(num, F(1,4))
# x^3 + x
rhs_lemma = padd(pmul(pmul(X,X),X), X)
results['cm_weierstrass_lemma_exact'] = (lhs_lemma == rhs_lemma)
results['cm_lemma_lhs_terms'] = {str(k): str(v) for k,v in sorted(lhs_lemma.items())}

# ---------- Probe 11: substitution x=iu, y=e^{-i pi/4} v : v^2=u^3-u -> y^2=x^3+x ----------
# Gaussian rationals: (a,b) = a + bi with Fraction
def gadd(p,q): return (p[0]+q[0], p[1]+q[1])
def gmul(p,q): return (p[0]*q[0]-p[1]*q[1], p[0]*q[1]+p[1]*q[0])
I = (F(0),F(1))
# y^2 = (e^{-i pi/4} v)^2 = e^{-i pi/2} v^2 = -i v^2
# x^3 + x = (iu)^3 + iu = -i u^3 + i u = -i(u^3 - u) = -i v^2  (using v^2 = u^3-u)
y2_coeff = gmul((F(0),F(-1)), (F(1),F(0)))  # -i * v^2 symbolically: coefficient of v^2 is -i
x3x_coeff_u3 = gmul(gmul(I,I),I)  # i^3 = -i
x3x_coeff_u = I
# check: y^2 = -i v^2 ; x^3+x = -i u^3 + i u = -i(u^3 - u) = -i v^2  => equal iff v^2 = u^3-u
results['substitution_exact'] = (y2_coeff == gadd(x3x_coeff_u3, (F(0),F(0))) ) # placeholder
# direct: -i*(u^3-u) == -i*u^3 + i*u ?
lhs_sub = gmul((F(0),F(-1)), (F(1),F(-1)))  # -i * (u^3 - u) as coeff pair on (u^3, u): (-i, +i)
rhs_sub = (x3x_coeff_u3[0], x3x_coeff_u[0]+0), None
# simpler: verify -i*(A - B) == -i*A + i*B with A=u^3,B=u as symbols: coefficients
c1 = gmul((F(0),F(-1)),(F(1),F(0)))   # -i * 1 (coeff of u^3 in -i(u^3-u)) = -i
c2 = gmul((F(0),F(-1)),(F(-1),F(0)))  # -i * (-1) (coeff of u) = +i
results['substitution_exact'] = (c1 == x3x_coeff_u3) and (c2 == x3x_coeff_u)

# ---------- Probe 12: G_k identities (general k page) ----------
okk = True
for k in [1,2,3]:
    for z in [complex(0.7,0.2), complex(1.1,-0.4), complex(0.3,0.9)]:
        Gk = cmath.exp(z**k)/z
        lhs = Gk**k
        rhs = k*cmath.exp(k*z**k)/(k*z**k)
        if abs(lhs-rhs) > 1e-9*max(1,abs(lhs)): okk = False
        # |G_k|=1 curve: e^{2Re(z^k)} = |z|^2
        if abs(abs(Gk)**2 - math.exp(2*(z**k).real)/abs(z)**2) > 1e-9: okk = False
results['G_k_identities'] = okk
# G_k(pz)=G_k(z) locus z^k = (ln p + 2 pi i m)/(p^k-1)
okk2 = True
for k in [1,2,3]:
    for p in [2,3,5]:
        for m in range(-1,2):
            zk = (math.log(p) + 2j*math.pi*m)/(p**k-1)
            z = zk**(1.0/k) if k>1 else zk
            # choose branch: any k-th root works since only z^k enters
            Gkz = cmath.exp(z**k)/z; Gkzp = cmath.exp((p*z)**k)/(p*z)
            if abs(Gkzp/Gkz - 1) > 1e-8: okk2 = False
results['G_k_dilation_locus'] = okk2
# Lang fibre: G_k(z)=1 <=> z = exp(-W_m(-k)/k) (complex W branches) -- verify k=1 against fixed points
# and multiplier k z^k = -W_m(-k): check numerically for k=1: z_k fixed point, k*z^k = z = -W_{-k-1}(-1)?
results['multiplier_k1'] = [round((1*z**1).real,4) for z in fps[:3]]

print(json.dumps(results, indent=1, default=str))
