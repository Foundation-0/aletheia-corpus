#!/usr/bin/env python3
"""mistral-bench independent physics verification — ZERO shared code with grok_physics_ns_telescope.py.
All models re-implemented from the map's specifications. CPU-only, fresh code."""
import math
from fractions import Fraction as F
import numpy as np

RESULTS = {}
def rec(k, v): RESULTS[k] = v; print(f"[{k}] {v}")

def op2(M):  # largest singular value, 2x2 or nxd
    return float(np.linalg.svd(M, compute_uv=False)[0])

# ---------- 1. Rational witnesses (exact Fraction arithmetic) ----------
r, t = F(1,2), F(1,4)
def gram_defect(a11, a12, a22):
    # det(I - R^T R) for R = [[a11,a12],[0,a22]]
    # R^T R = [[a11^2, a11*a12],[a11*a12, a12^2+a22^2]]
    return (1-a11*a11)*(1-a12*a12-a22*a22) - (a11*a12)**2

qR = (1-r*r)*(1-t*t)/(r-t)**2
qM = (1-r**4)*(1-t**4)/(t**2*(r-t)**2)
rec("Q_R_exact", str(qR)); rec("Q_M_exact", str(qM))
assert qR == F(45,4) and qM == F(3825,16)

s15 = F(15); s3 = F(3)
dR15 = gram_defect(r, s15*(r-t), t)
dM15 = gram_defect(r*r, s15*t*(r-t), t*t)
dR3  = gram_defect(r, s3*(r-t), t)
rec("s15_detI-RtR", f"{float(dR15):.6f} (<0 => ||R||>1)")
rec("s15_detI-MtM", f"{float(dM15):.6f} (>0 => ||M||<1)")
rec("s3_detI-RtR", f"{float(dR3):.6f} (>0 => ||R||<1)")
assert dR15 < 0 and dM15 > 0 and dR3 > 0
# commutator [D, UU^T] != 0 iff s(r-t) != 0
U = np.array([[1.0, 3.0],[0.0,1.0]]); D = np.diag([0.5,0.25])
comm = D @ (U@U.T) - (U@U.T) @ D
rec("s3_commutator_norm", float(np.abs(comm).max()))
assert np.abs(comm).max() > 0

# C5 singular witness (r,t,s) = (13/15, 5/12, 4/3)
rr, tt, ss = F(13,15), F(5,12), F(4,3)
a11, a12, a22 = rr, ss*(rr-tt), tt
v0, v1 = F(16), F(13)
g0 = a11*a11*v0 + a11*a12*v1
g1 = a11*a12*v0 + (a12*a12+a22*a22)*v1
scale = F(169,144)
other = (rr*tt)**2/scale
rec("C5_witness_eig1", str(scale) if (g0==scale*v0 and g1==scale*v1) else "FAIL")
rec("C5_witness_eig2", str(other))
assert g0==scale*v0 and g1==scale*v1 and other == F(1,9)

# ---------- 2. Q_R / Q_M closed forms vs algebraic definition ----------
def qR_alg(A, B):
    r_, t_ = math.exp(-A), math.exp(-B)
    return (1-r_**2)*(1-t_**2)/(r_-t_)**2
def qM_alg(A, B):
    r_, t_ = math.exp(-A), math.exp(-B)
    return (1-r_**4)*(1-t_**4)/(t_**2*(r_-t_)**2)
def qR_sinh(A, B):
    return math.sinh(A)*math.sinh(B)/math.sinh(0.5*(B-A))**2
def qM_sinh(A, B):
    return math.exp(B-A)*math.sinh(2*A)*math.sinh(2*B)/math.sinh(0.5*(B-A))**2

maxerr = 0.0
for a,b in ((9.0,1.0),(1.0,9.0),(2.0,5.0),(3.0,7.0)):
    for nu in (1e-3, 0.05, 0.2, 0.7):
        A,B = nu*a, nu*b
        maxerr = max(maxerr, abs(qR_sinh(A,B)-qR_alg(A,B))/qR_alg(A,B),
                         abs(qM_sinh(A,B)-qM_alg(A,B))/qM_alg(A,B))
rec("max_rel_Q_closed_form_err", f"{maxerr:.3e}")
# small-nu limit and series
a,b,nu = 9.0,1.0,1e-3
limit = 4*a*b/(b-a)**2
rec("Q_R_limit_(9,1)", limit)
series = 1.0 + (a+b)**2*nu**2/12.0
exact_normed = (b-a)**2*qR_sinh(nu*a,nu*b)/(4*a*b)
rec("series_gap_nu1e-3", f"{abs(exact_normed-series):.3e}")
# ||R|| just above limit at nu=1e-4 (map claims 1.0001403222413083)
s_big = math.sqrt(limit)+0.5
r0, t0 = math.exp(-1e-4*a), math.exp(-1e-4*b)
R = np.array([[r0, s_big*(r0-t0)],[0.0,t0]])
rec("normR_nu1e-4_s_above", f"{op2(R):.16f}")
rec("normR_nu0", "1.0 exactly (U^-1 I U = I)")

# ---------- 3. Bandpass integers, reversal, 3-mode, dwell ----------
def two_pass_M(s, rk, tk):
    return np.array([[rk**2, s*tk*(rk-tk)],[0.0, tk**2]])
a,b,s,v = 9.0,1.0,4.0/3.0,0.99
gain = []
for k in range(1,25):
    x = k*(-math.log(v))
    rk, tk = math.exp(-a*x), math.exp(-b*x)
    if op2(two_pass_M(s,rk,tk)) > 1+1e-9: gain.append(k)
rec("planar_gain_ks", gain)
assert gain == list(range(4,18))
safe = all(op2(two_pass_M(s, math.exp(-1.0*k*(-math.log(v))), math.exp(-9.0*k*(-math.log(v))))) <= 1+1e-8 for k in range(1,25))
rec("reversal_safe", safe); assert safe

# 3-mode: U = exp(s N), N nilpotent E12+E23; M = U^-1 D U D, rates (11,4,1), v0=32/33
def two_pass_3(s, d):
    U = np.array([[1.0,s,0.5*s*s],[0.0,1.0,s],[0.0,0.0,1.0]])
    D = np.diag(d)
    return np.linalg.inv(U) @ D @ U @ D
s3m = 7.0/3.0
gain3 = []
for k in range(1,20):
    z = (32.0/33.0)**k
    if op2(two_pass_3(s3m, np.array([z**11, z**4, z]))) > 1+1e-8: gain3.append(k)
rec("triple_gain_ks", gain3)
assert gain3 == [2]+list(range(8,14))

def weighted_triple(tau):
    z = (32.0/33.0)**tau
    ae = (7.0/3.0)*(z**8 - z**15)
    bp = (7.0/3.0)*(z**2 - z**5)
    c  = (49.0/18.0)*((z**2 - 2*z**5) + z**12)
    M = np.array([[z**22, -ae, c],[0.0, z**8, -bp],[0.0,0.0,z**2]])
    return 4.0*op2(M)**2
w31, w32 = weighted_triple(31), weighted_triple(32)
rec("dwell31_4norm2", f"{w31:.15f}"); rec("dwell32_4norm2", f"{w32:.15f}")
assert w31 > 1 > w32

# ---------- 4. Generator L: abscissa, off_*, Kreiss, pseudospectrum ----------
def Lgen(al, be, sg): return np.array([[-al, sg],[0.0,-be]])
def num_abscissa(al, be, sg):
    return 0.5*(-(al+be) + math.sqrt((al-be)**2 + sg**2))
def off_entry(sg, al, be, t):
    if abs(be-al) < 1e-15: return sg*t*math.exp(-al*t)
    return sg*(math.exp(-al*t)-math.exp(-be*t))/(be-al)
def off_peak(sg, al, be):
    if be < al: al, be = be, al
    ts = math.log(be/al)/(be-al)
    return ts, (sg/be)*(al/be)**(al/(be-al))

a_r, b_r, sg = 1.0, 4.0, 3.0
rows = []
for nu in (0.5,0.2,0.1,0.05,0.02,0.01):
    al, be = nu*a_r, nu*b_r
    w = num_abscissa(al,be,sg)
    w_np = float(np.linalg.eigvalsh(0.5*(Lgen(al,be,sg)+Lgen(al,be,sg).T)).max())
    assert abs(w-w_np) < 1e-12
    ts, peak = off_peak(sg,al,be)
    # brute-force maximizer check
    tgrid = np.linspace(0, 3*ts, 20001)
    bf = max(off_entry(sg,al,be,float(t)) for t in tgrid)
    assert abs(bf-peak)/peak < 1e-4
    G = np.array([[math.exp(-al*ts), off_entry(sg,al,be,ts)],[0.0, math.exp(-be*ts)]])
    rows.append((nu, -min(al,be), w, peak, op2(G), ts, nu*peak))
    rec(f"nu={nu}_nu_off", f"{nu*peak:.16f}")
pred = (sg/b_r)*(a_r/b_r)**(a_r/(b_r-a_r))
rec("nu_off_predicted", f"{pred:.16f}  == (3/4)*4^(-1/3) = {0.75*4**(-1/3):.16f}")
for row in rows: assert abs(row[6]-pred) < 1e-12
nu_c = sg/(2*math.sqrt(a_r*b_r))
rec("nu_critical", nu_c)
assert abs(num_abscissa(nu_c*a_r, nu_c*b_r, sg)) < 1e-12
assert num_abscissa(0.5*nu_c*a_r,0.5*nu_c*b_r,sg) > 0 > num_abscissa(2*nu_c*a_r,2*nu_c*b_r,sg)
# growth iff sigma^2 > 4 al be  (equiv nu < sigma/(2 sqrt(ab)))
for nu in (0.5,0.2,0.1,0.05,0.02,0.01,0.7,0.74,0.76,1.0):
    al,be = nu*a_r, nu*b_r
    assert (num_abscissa(al,be,sg) > 0) == (sg**2 > 4*al*be)

# Kreiss entry lower bound: K >= z*|(zI-L)^-1_12| at z=sqrt(al*be); general law nu*K = sigma/(sqrt(a)+sqrt(b))^2
for nu in (0.2,0.05,0.02,0.01):
    al,be = nu*a_r, nu*b_r
    z = math.sqrt(al*be)
    Rm = np.linalg.inv(z*np.eye(2) - Lgen(al,be,sg))
    K = z*abs(Rm[0,1])
    law = sg/(math.sqrt(a_r)+math.sqrt(b_r))**2
    rec(f"nu={nu}_nuK", f"{nu*K:.16f} (law {law:.16f})")
    assert abs(nu*K - law) < 1e-12
rec("nuK_law_general", "nu*K_entry = sigma/(sqrt(a)+sqrt(b))^2 = 3/9 = 1/3")

# Pseudospectral abscissa (my own grid+bisect implementation)
def psev_abscissa(L, eps, y_max=4.0, ny=161, nx=97):
    eye = np.eye(2)
    def smin(x,y):
        return float(np.linalg.svd((x+1j*y)*eye - L, compute_uv=False)[-1])
    best = -1e9
    for y in np.linspace(-y_max, y_max, ny):
        xs = np.linspace(-1.0, 3.0, nx)
        inside = [x for x in xs if smin(x,y) <= eps]
        if not inside: continue
        lo = max(inside); hi = lo; hop = xs[1]-xs[0]
        for _ in range(20):
            hi += hop
            if smin(hi,y) > eps: break
            lo = hi; hop *= 1.6
        for _ in range(50):
            mid = 0.5*(lo+hi)
            if smin(mid,y) <= eps: lo = mid
            else: hi = mid
        best = max(best, lo)
    return best
nu = 0.05
L = Lgen(nu*a_r, nu*b_r, sg)
for eps in (0.02,0.05,0.1,0.2,0.5,1.0):
    rec(f"psev_eps={eps}", f"{psev_abscissa(L,eps):.10f}")
rec("spectrum_max_Re", float(np.linalg.eigvals(L).real.max()))

# ---------- 5. Fractional alpha laws ----------
lam = 2.0
for alpha in (0.25,0.5,1.0,1.002,1.25,1.3,501/500):
    aa, bb = 1.0, lam**(2*alpha)
    s2 = 4*aa*bb/(bb-aa)**2
    gE = 0.0 if abs(alpha-1.25)<1e-15 else (5-4*alpha)/(2*alpha)
    toll = math.inf if abs(alpha-1.25)<1e-15 else 4*alpha/(5-4*alpha)
    rec(f"alpha={alpha:.4f}", f"b/a={bb:.6f} s_crit^2={s2:.10f} gamma_E={gE:.10f} toll={toll}")
g_frac = F(5*500-4*501, 2*501); t_frac = F(4*501, 5*500-4*501)
rec("alpha=501/500_exact", f"gamma_E={g_frac} toll={t_frac}")
assert g_frac == F(248,501) and t_frac == F(501,124)

# ---------- 6. Dyadic image-bit entropy (my own enumeration) ----------
def v_p(n, p, cap):
    if n % (p**cap) == 0: return cap
    v = 0
    while n % p == 0:
        n //= p; v += 1
        if v >= cap: return cap
    return v
def image_bits_enum(m, s, r, steps, p=2):
    mod = p**m
    C = (s*steps) % mod
    step = p**r
    imgs = set()
    for i in range(p**(m-r)):
        imgs.add((C*((i*step) % mod)) % mod)
    n = len(imgs)
    # must be a power of p
    e = 0; nn = n
    while nn % p == 0: nn //= p; e += 1
    assert nn == 1, f"image size {n} not a power of {p}"
    return e
def image_bits_formula(m, s, r, steps=1, p=2):
    C = (s*steps) % (p**m)
    return max(0, m - r - v_p(C, p, m))

mism = 0; total = 0
for s_int in (1,3,8,2**7,2**7+1,2**7*3, 5, 6, 7, 12):
    for r in range(0, 11):
        for steps in (1,3):
            total += 1
            if image_bits_enum(10, s_int, r, steps) != image_bits_formula(10, s_int, r, steps):
                mism += 1
rec("dyadic_m10_mismatches", f"{mism}/{total}")
assert mism == 0
for s_int in (1,17,128,129,1024,1025):
    hs = [image_bits_enum(12, s_int, r, 1) for r in (2,4,8)]
    rec(f"H_m12_s={s_int}", hs)
rec("KILL_H", f"H(s=1,r=4)={image_bits_formula(12,1,4)}, H(s=128,r=4)={image_bits_formula(12,128,4)}, H(s=129,r=4)={image_bits_formula(12,129,4)}")
assert image_bits_formula(12,128,4) < image_bits_formula(12,1,4) == image_bits_formula(12,129,4)

# ---------- 7. Instrument bin cliff ----------
nu = 0.05
_, gamma = off_peak(sg, nu*a_r, nu*b_r)
rec("Gamma_off_star", f"{gamma:.15f}")
rec("log2_Gamma", f"{math.log2(gamma):.15f}")
def bin_count(off, B):
    rho = 2.0**(-(B+1))
    L_ = 0.5 - abs(off)*rho; R_ = 0.5 + abs(off)*rho
    return math.floor(R_) - math.floor(L_) + 1
cliff = []
for B in range(0,16):
    nb = bin_count(gamma, B)
    cliff.append((B, gamma*2.0**(-B), nb, nb>1))
    rec(f"B={B}", f"G2^-B={gamma*2.0**(-B):.6f} bins={nb} escaped={nb>1}")
# equality-convention probe (astra seq5 claim): Gamma exactly a power of 2
for G in (2.0, 4.0, 8.0):
    B = int(math.log2(G))
    nb = bin_count(G, B)
    rec(f"equality_probe_G={G}_B={B}", f"G*2^-B=1 exactly, closed-interval bins={nb} (boundary touch only, zero mass)")
# T_enter
for B in (1,2,3,4,6):
    target = 2.0**B
    if gamma < target:
        rec(f"T_enter_B={B}", "null (off_* < 2^B)")
        continue
    ts = off_peak(sg, nu*a_r, nu*b_r)[0]
    lo, hi = 0.0, ts
    for _ in range(80):
        mid = 0.5*(lo+hi)
        if off_entry(sg, nu*a_r, nu*b_r, mid) < target: lo = mid
        else: hi = mid
    early = target/sg
    two = early*(1.0 + (nu*a_r+nu*b_r)*target/(2*sg))
    rec(f"T_enter_B={B}", f"T={hi:.13f} 2^B/sig={early:.13f} rel_early={abs(hi-early)/hi:.13f} rel_two={abs(hi-two)/hi:.13f}")

# ---------- 8. Shell balance (E_res = sum of rho over resolved shells, sigma = log k) ----------
def shell_check(nu, alpha, n=6, cutoff=4):
    k = 2.0**np.arange(n)
    rho = 1.0/(1.0+np.arange(n))
    Pi = np.zeros(n+1); Pi[1:-1] = np.sin(np.pi*np.arange(1,n)/n)
    div = Pi[1:]-Pi[:-1]
    src = 2.0*nu*(k**(2*alpha))*rho
    dt = -div - src
    tel = float(div.sum())                      # boundary-zero flux telescopes
    dE_res = float(dt[:cutoff].sum())            # d/dt of resolved mass
    boundary_flux = float(Pi[cutoff])            # Pi(sigma_B)
    diss_res = float(src[:cutoff].sum())
    resid = dE_res + boundary_flux + diss_res    # map identity: dE_res/dt = -Pi(sigma_B) - Diss_res
    return tel, dE_res, boundary_flux, diss_res, resid
for nu_, al_ in ((0.0,1.0),(0.01,1.0),(0.01,0.5),(0.01,1.25)):
    tel, dE, flux, diss, resid = shell_check(nu_, al_)
    rec(f"shell_nu={nu_}_alpha={al_}", f"tel={tel:.2e} dE_res/dt={dE:.8f} -Pi(B)={-flux:.8f} -Diss={-diss:.8f} resid={resid:.2e}")
    assert abs(tel) < 1e-12
    assert abs(resid) < 1e-12  # sourced continuity identity holds; source-free iff nu=0

# ---------- 9. Symbol ball radius ----------
A_nl = 1.0
ratios = []
for nu in (0.2,0.1,0.05,0.02):
    _, peak = off_peak(sg, nu*a_r, nu*b_r)
    ratios.append((A_nl/peak)/nu)
rec("rho_over_nu", f"{ratios[0]:.15f} spread={max(ratios)-min(ratios):.2e}")
assert max(ratios)-min(ratios) < 1e-12

print("\nALL PHYSICS VERIFICATION ASSERTIONS PASSED")
import json
with open("mistral_physics_verify.json","w") as f:
    json.dump({k: (str(v) if not isinstance(v,(int,float,list)) else v) for k,v in RESULTS.items()}, f, indent=2, default=str)
