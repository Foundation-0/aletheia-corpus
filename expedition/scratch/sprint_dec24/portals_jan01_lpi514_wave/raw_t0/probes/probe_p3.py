#!/usr/bin/env python3
"""Portal 3 (blakestone-x) exact probes. Pure stdlib, int/Fraction/Decimal, 0 bare asserts."""
import sys, math, json, urllib.request, random
from fractions import Fraction
from decimal import Decimal, getcontext
getcontext().prec = 60

RESULTS = []
def check(name, cond, detail=""):
    RESULTS.append((name, bool(cond), detail))
    print(("PASS" if cond else "FAIL"), "|", name, "|", detail)

D = Decimal

print("=== P3.A: Stable Spectral Multiset Recovery — Theorem 1 certificate ===")
# --- exact polynomial identity: recursion == truncated exp (Fractions) ---
def trunc_exp_coeffs(bhat, M):
    """coeffs p_k of [exp(-sum_{n=2}^M bhat_n z^n/n)]_{<=M} via exact recursion"""
    p = [Fraction(0)] * (M + 1)
    p[0] = Fraction(1)
    if M >= 1: p[1] = Fraction(0)
    for k in range(2, M + 1):
        s = Fraction(0)
        for n in range(2, k + 1):
            s += bhat[n] * p[k - n]
        p[k] = -s / k
    return p

def trunc_exp_direct(bhat, M):
    """direct: exp of polynomial via series, truncated — exact Fractions"""
    # g(z) = -sum bhat_n z^n / n ; exp(g) = sum g^j / j!
    g = [Fraction(0)] * (M + 1)
    for n in range(2, M + 1):
        g[n] = -bhat[n] / n
    # exp(g) mod z^{M+1}
    res = [Fraction(0)] * (M + 1)
    res[0] = Fraction(1)
    # iterative: res = res * (1 + g + g^2/2! + ...) — do power series exp
    # use standard algorithm: e = exp(g); e' = e * g'
    e = [Fraction(0)] * (M + 1)
    e[0] = Fraction(1)
    for k in range(1, M + 1):
        s = Fraction(0)
        for j in range(1, k + 1):
            s += j * g[j] * e[k - j]
        e[k] = s / k
    return e

random.seed(3)
M = 12
bhat = {n: Fraction(random.randint(-5, 5), random.randint(1, 4)) for n in range(2, M + 1)}
p1 = trunc_exp_coeffs(bhat, M)
p2 = trunc_exp_direct(bhat, M)
check("recursion k*p_k = -sum bhat_n p_{k-n} == direct truncated exp (exact Fractions, M=12)",
      p1 == p2, f"max diff = {max(abs(a-b) for a,b in zip(p1,p2))}")

# --- numeric certificate check: |P_M(z) - D(z)| <= E(M,eps;B,R) on |z| <= R ---
def dec_exp(x): return x.exp()
def build_instance(lambdas, eps, noise_seed):
    """lambdas: list of Fraction (real, |lam|<=1). Returns b_n exact, bhat noisy."""
    rnd = random.Random(noise_seed)
    B = sum(l * l for l in lambdas)
    b = {}
    for n in range(2, 60):
        b[n] = sum(l ** n for l in lambdas)
    bhat = {}
    for n in range(2, 60):
        e = Fraction(rnd.randint(-1000, 1000), 1000) * eps  # |e| <= eps
        bhat[n] = b[n] + e
    return B, b, bhat

def D_of_z(lambdas, z):
    """D(z) = prod (1 - z*lam) * exp(z*lam) in Decimal (z real Decimal)"""
    prod = D(1)
    for l in lambdas:
        lz = D(l.numerator) / D(l.denominator)
        prod *= (1 - z * lz) * dec_exp(z * lz)
    return prod

def P_of_z(bhat, M, z):
    p = trunc_exp_coeffs({n: bhat[n] for n in range(2, M + 1)}, M)
    zd = z
    s = D(0)
    zp = D(1)
    for k in range(M + 1):
        s += D(p[k].numerator) / D(p[k].denominator) * zp
        zp *= zd
    return s

def E_bound(M, eps, B, R):
    epsD = D(eps.numerator) / D(eps.denominator)
    BD = D(B.numerator) / D(B.denominator)
    RD = D(R.numerator) / D(R.denominator)
    t1 = epsD * dec_exp(BD + epsD) * (2 * RD) ** (M + 1)
    t2 = dec_exp(2 * BD * RD * RD) * (D(2) ** (-M))
    return t1 + t2

lambdas = [Fraction(1, 2), Fraction(-1, 3), Fraction(1, 4)]
eps = Fraction(1, 1000)
B, b, bhat = build_instance(lambdas, eps, 42)
check("instance: B = sum lam^2 = 61/144", B == Fraction(61, 144), f"B={B}")
R = Fraction(1, 4)
for M in (20, 30):
    E = E_bound(M, eps, B, R)
    worst = D(0); worstz = None
    for zi in range(-4, 5):
        z = D(zi) / D(4) * D(R.numerator) / D(R.denominator)
        Pz = P_of_z(bhat, M, z)
        Dz = D_of_z(lambdas, z)
        diff = abs(Pz - Dz)
        if diff > worst: worst, worstz = diff, z
    check(f"Thm1 certificate: max|P_M - D| on |z|<=R=1/4 (M={M}) <= E(M,eps;B,R)",
          worst <= E, f"max diff={float(worst):.3e} at z={float(worstz):.3f}, E={float(E):.3e}, ratio={float(worst/E):.3f}")

# adversarial: several random instances
random.seed(7)
viol = 0; tested = 0; worstratio = 0
for trial in range(6):
    ls = [Fraction(random.randint(-8, 8), random.randint(2, 9)) for _ in range(random.randint(2, 4))]
    ls = [l for l in ls if abs(l) <= 1 and l != 0]
    if not ls: continue
    eps2 = Fraction(1, 10 ** random.randint(3, 6))
    B2, b2, bh2 = build_instance(ls, eps2, 100 + trial)
    R2 = Fraction(1, 4)
    M2 = 25
    E2 = E_bound(M2, eps2, B2, R2)
    worst = D(0)
    for zi in range(-4, 5):
        z = D(zi) / D(4) * D(R2.numerator) / D(R2.denominator)
        diff = abs(P_of_z(bh2, M2, z) - D_of_z(ls, z))
        if diff > worst: worst = diff
    tested += 1
    if worst > E2: viol += 1
    worstratio = max(worstratio, float(worst / E2))
check(f"Thm1 certificate adversarial: {tested} random instances, 0 violations", viol == 0,
      f"violations={viol}, worst ratio diff/E={worstratio:.3f}")

# --- Theorem 2 parameter magnitudes (vacuity check) ---
B3 = Fraction(61, 144); R0 = 2; R3 = R0 + 2  # R=4
N3 = -((-B3 * R3 * R3).numerator // (B3 * R3 * R3).denominator)  # ceil(B R^2)
N3 = math.ceil(float(B3 * R3 * R3))
delta = Fraction(1, 8 * (N3 + 1)) / 2  # < 1/(8(N+1))
# L = e^{-3BR^2} min(1, delta/(2R))^{4BR^2}
BR2 = float(B3 * R3 * R3)
Llog = -3 * BR2 + 4 * BR2 * math.log(min(1.0, float(delta) / (2 * R3)))
# need M > (2BR^2 + log(2/L))/log 2
Mreq = (2 * BR2 + (math.log(2) - Llog)) / math.log(2)
# eps < min(1, 0.5 * L * e^{-B-1} * (2R)^{-M-1})
logeps = math.log(0.5) + Llog + float(-B3 - 1) - (Mreq + 1) * math.log(2 * R3)
check("Thm2 sufficient parameters are astronomically small (certificate practically vacuous)",
      Mreq > 100 and logeps < -100,
      f"N=ceil(BR^2)={N3}, required M > {Mreq:.0f}, required log(eps) < {logeps:.0f} (eps ~ 10^{logeps/math.log(10):.0f})")

# --- section 7 limitation: adding small multiplier lam perturbs b_n by lam^n, |lam^n| <= |lam|^2 (n>=2) ---
lam = Fraction(1, 1000)
ok7 = all(abs(lam ** n) <= lam ** 2 for n in range(2, 10))
check("sec7: |lam^n| <= |lam|^2 for n>=2, |lam|<=1 (moment perturbation bound)", ok7,
      f"lam=1/1000: lam^2={float(lam**2):.2e}, lam^5={float(lam**5):.2e}; reciprocal zero at 1/lam={float(1/lam):.0f} (arbitrarily far)")

print("=== P3.B: A245211 fixed points of f(n) = sum_{d|n, d<n} d*tau(d) ===")
LIM = 2_000_000
tau = [0] * (LIM + 1)
for i in range(1, LIM + 1):
    for j in range(i, LIM + 1, i):
        tau[j] += 1
f = [0] * (LIM + 1)
for d in range(1, LIM + 1):
    v = d * tau[d]
    for m in range(2 * d, LIM + 1, d):
        f[m] += v
fixed = [n for n in range(1, LIM + 1) if f[n] == n]
check("f(21) = 1*1 + 3*2 + 7*2 = 21 (proper divisors)", f[21] == 21 and 1*1 + 3*2 + 7*2 == 21,
      f"f(21)={f[21]}")
check(f"fixed points of f in [1,{LIM}] == {{21}} only (Krizek/A245211 claim)", fixed == [21],
      f"found {fixed}")
# omega(n) <= 3 subset check
fixed3 = [n for n in fixed if len(set()) == 0]  # placeholder
omega = [0] * (LIM + 1)
for p in range(2, LIM + 1):
    if tau[p] == 2:
        for m in range(p, LIM + 1, p):
            omega[m] += 1
fixed_le3 = [n for n in range(1, LIM + 1) if f[n] == n and omega[n] <= 3]
check(f"fixed points with <=3 distinct prime factors in [1,{LIM}] == {{21}}", fixed_le3 == [21],
      f"found {fixed_le3}")

print("=== P3.C: A278211 rook mobility (C brute force) ===")
import subprocess
def rookmob(h, w, idcheck=0):
    p = subprocess.run(["./rookmob", str(h), str(w), str(idcheck)], capture_output=True, text=True, timeout=280)
    out = p.stdout.splitlines()
    M = None; idok = None
    for line in out:
        if line.startswith("M "): M = int(line.split()[1])
        if line.startswith("IDENTITY"): idok = line
    return M, idok, out

claims = {(1,1): 0, (1,2): 1, (1,3): 2, (1,4): 4, (1,5): 6, (2,2): 4, (2,3): 7, (2,4): 10, (2,5): 14,
          (3,3): 12, (3,4): 18, (3,5): 24, (4,4): 28, (4,5): 37, (5,5): 48}
allok = True; det = ""
for (hh, ww), claim in sorted(claims.items()):
    Mv, _, _ = rookmob(hh, ww)
    ok = Mv == claim
    if not ok: allok = False
    det += f"M({hh},{ww})={Mv} vs {claim} {'OK' if ok else 'MISMATCH'}; "
check("A278211 rook mobility: all brute-forceable claimed values match", allok, det)
# formula checks
check("formula 4(n-2)^2+8 at n=7 gives 108 (their table)", 4 * 25 + 8 == 108, "4*25+8=108")
check("formula 4(h-2)(w-2)+8 at (8,8) gives 152", 4 * 36 + 8 == 152, "152")
# identity check on 3x3 and 4x4
_, idok3, _ = rookmob(3, 3, 1)
_, idok4, _ = rookmob(4, 4, 1)
check("boundary-prefix identity 4hw - V = 4q + P holds on ALL subsets of 3x3 and 4x4",
      idok3 and "OK" in idok3 and idok4 and "OK" in idok4, f"3x3: {idok3}; 4x4: {idok4}")

print("=== P3.D: PSD permanent trace-deficit inequality (exact Fractions) ===")
def ryser_per(A):
    n = len(A)
    total = Fraction(0)
    for S in range(1 << n):
        prod = Fraction(1)
        bits = bin(S).count("1")
        for i in range(n):
            rowsum = Fraction(0)
            for j in range(n):
                if (S >> j) & 1:
                    rowsum += A[i][j]
            prod *= rowsum
        total += (-1) ** (n - bits) * prod
    return total

def mat_mul(A, B):
    n = len(A); m = len(B[0]); k = len(B)
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(m)] for i in range(n)]
def transpose(A): return [list(r) for r in zip(*A)]
def trace(A): return sum(A[i][i] for i in range(len(A)))
def eye(n): return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
def mat_sub(A, B): return [[A[i][j] - B[i][j] for j in range(len(A))] for i in range(len(A))]

# identity: per(I-D) = sum_S (-1)^|S| per(D[S])
random.seed(11)
okid = True
for trial in range(20):
    n = random.randint(2, 5)
    Dm = [[Fraction(random.randint(-3, 3), random.randint(1, 4)) for _ in range(n)] for _ in range(n)]
    lhs = ryser_per(mat_sub(eye(n), Dm))
    rhs = Fraction(0)
    for S in range(1 << n):
        idx = [i for i in range(n) if (S >> i) & 1]
        sub = [[Dm[i][j] for j in idx] for i in idx]
        rhs += (-1) ** len(idx) * ryser_per(sub)
    if lhs != rhs: okid = False
check("identity per(I-D) = sum_S (-1)^|S| per(D[S]) (exact, 20 random rational D)", okid, "20/20" if okid else "MISMATCH")

# inequality per(A) <= 2^{-tr(I-A)} for random Hermitian contractions 0<=A<=I
random.seed(13)
viol = 0; tested = 0; margin = 1e9
for trial in range(60):
    n = random.randint(2, 5)
    # A = B B^T / s with s large enough that A <= I (check via float eigenvalues approx: use Gershgorin)
    Bm = [[Fraction(random.randint(-4, 4), random.randint(1, 3)) for _ in range(n)] for _ in range(n)]
    A = mat_mul(Bm, transpose(Bm))
    # scale so that A <= I: use trace bound — scale by (trace+1)
    tr = trace(A)
    scale = tr + 1
    A = [[A[i][j] / scale for j in range(n)] for i in range(n)]
    # verify 0 <= A <= I approximately (float eigenvalues via power iteration on I-A? use Gershgorin on I-A)
    # Gershgorin: A <= I iff for I-A all Gershgorin discs in right half plane... do float check:
    Af = [[float(A[i][j]) for j in range(n)] for i in range(n)]
    # smallest eigenvalue of A via inverse power? simple: check A PSD by Cholesky float
    import copy
    def is_psd(M):
        n = len(M)
        L = [[0.0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i+1):
                s = sum(L[i][k]*L[j][k] for k in range(j))
                if i == j:
                    if M[i][i] - s <= 1e-12: return False
                    L[i][j] = math.sqrt(M[i][i] - s)
                else:
                    L[i][j] = (M[i][j] - s) / L[j][j]
        return True
    def max_eig_leq_one(M):
        # Gershgorin upper bound on eigenvalues of M
        n = len(M)
        for i in range(n):
            r = sum(abs(M[i][j]) for j in range(n) if j != i)
            if M[i][i] + r > 1 + 1e-9: return False
        return True
    if not is_psd(Af) or not max_eig_leq_one(Af):
        continue
    tested += 1
    per = ryser_per(A)
    deficit = trace(mat_sub(eye(n), A))
    lhs = float(per)
    rhs = 2.0 ** (-float(deficit))
    if lhs > rhs * (1 + 1e-9):
        viol += 1
        print(f"  VIOLATION: per={lhs} > 2^-deficit={rhs}, deficit={float(deficit)}")
    margin = min(margin, rhs - lhs)
check(f"per(A) <= 2^-tr(I-A) on {tested} random rational Hermitian contractions (exact per, float compare)",
      viol == 0, f"violations={viol}, min margin={margin:.3e}")
# equality cases (exact)
Half = [[Fraction(1,2), Fraction(1,2)], [Fraction(1,2), Fraction(1,2)]]
per_half = ryser_per(Half)
check("equality block (1/2)[[1,1],[1,1]]: per = 1/2 = 2^-1, deficit = 1 (exact)",
      per_half == Fraction(1,2) and trace(mat_sub(eye(2), Half)) == 1, f"per={per_half}")
I3 = eye(3)
check("identity block: per(I_3) = 1 = 2^0, deficit 0 (exact)", ryser_per(I3) == 1 and trace(mat_sub(eye(3), I3)) == 0, "per=1")
# direct sum of half-block and identity: per multiplies, deficits add
A4 = [[Fraction(0)]*4 for _ in range(4)]
for i in range(2):
    for j in range(2):
        A4[i][j] = Half[i][j]
A4[2][2] = Fraction(1); A4[3][3] = Fraction(1)
per4 = ryser_per(A4)
def4 = trace(mat_sub(eye(4), A4))
check("direct sum half-block + I_2: per = 1/2, deficit = 1, equality holds (exact)",
      per4 == Fraction(1,2) and def4 == 1, f"per={per4}, deficit={def4}")

print("=== P3.E: Fourier zero of regular dodecagon (area pi) ===")
def dodecagon_ft_zero():
    # regular dodecagon, area pi: circumradius R = sqrt(pi/3); vertices at angles 15°+30°k (edge midpoints on axes)
    R = math.sqrt(math.pi / 3)
    verts = [(R * math.cos(math.radians(15 + 30 * k)), R * math.sin(math.radians(15 + 30 * k))) for k in range(12)]
    area = 0.0
    for i in range(12):
        x1, y1 = verts[i]; x2, y2 = verts[(i + 1) % 12]
        area += x1 * y2 - x2 * y1
    area = abs(area) / 2
    def ft(t, ang):
        # FT along direction ang at frequency t: int_P e^{i t (cos ang x + sin ang y)} dA via divergence theorem
        ux, uy = math.cos(ang), math.sin(ang)
        total = 0j
        m = len(verts)
        for i in range(m):
            ax, ay = verts[i]; bx, by = verts[(i + 1) % m]
            ex, ey = bx - ax, by - ay
            L = math.hypot(ex, ey)
            # outward normal for CCW polygon: (ey, -ex)/L
            nx, ny = ey / L, -ex / L
            c = t * (ux * nx + uy * ny)  # xi . n
            kdot = t * (ux * ex + uy * ey)  # xi . (b-a)
            if abs(kdot) < 1e-14:
                edge_int = L * complex(math.cos(t * (ux * ax + uy * ay)), math.sin(t * (ux * ax + uy * ay)))
            else:
                phase = t * (ux * ax + uy * ay)
                edge_int = L * complex(math.cos(phase), math.sin(phase)) * (complex(math.cos(kdot), math.sin(kdot)) - 1) / (1j * kdot)
            total += c * edge_int
        return (total / (1j * t * t)).real if t != 0 else area
    # find first zero along several directions
    best = None
    for angdeg in range(0, 30, 3):
        ang = math.radians(angdeg)
        lo, hi = 3.0, 4.5
        flo = ft(lo, ang)
        # scan for sign change
        prev_t, prev_f = lo, flo
        zero = None
        t = lo
        while t < hi:
            t += 0.001
            f = ft(t, ang)
            if prev_f == 0 or f == 0 or (prev_f < 0) != (f < 0):
                a, b = prev_t, t
                for _ in range(60):
                    mid = (a + b) / 2
                    fm = ft(mid, ang)
                    if (fm < 0) == (ft(a, ang) < 0): a = mid
                    else: b = mid
                zero = (a + b) / 2
                break
            prev_t, prev_f = t, f
        if zero is not None and (best is None or zero < best):
            best = zero
    return best, area

k_claim = 3.831712243963647954
k_num, area_num = dodecagon_ft_zero()
check("dodecagon area = pi (construction)", abs(area_num - math.pi) < 1e-9, f"area={area_num:.12f}")
check(f"kappa(dodecagon) numeric = {k_num:.12f} vs claimed k = {k_claim}", 
      k_num is not None and abs(k_num - k_claim) < 2e-6,
      f"numeric={k_num}, claimed={k_claim}, diff={abs(k_num-k_claim) if k_num else None:.2e}")
# disk comparison: j_{1,1}
def bessel_j1(x):
    s = 0.0
    for m in range(60):
        term = ((-1) ** m) / (math.factorial(m) * math.factorial(m + 1)) * (x / 2) ** (2 * m + 1)
        s += term
        if abs(term) < 1e-18: break
    return s
lo, hi = 3.0, 4.0
for _ in range(80):
    mid = (lo + hi) / 2
    if bessel_j1(mid) > 0: lo = mid
    else: hi = mid
j11 = (lo + hi) / 2
check("j_{1,1} = 3.8317059702 (disk first zero)", abs(j11 - 3.8317059702) < 1e-9, f"j11={j11:.12f}")
check("dodecagon advantage over disk k - j11 ~ 0.00000627 (claimed)", abs((k_claim - j11) - 0.00000627) < 2e-7,
      f"k - j11 = {k_claim - j11:.8f}")
check("bound arithmetic: k + 0.00000518 < 3.831717424", k_claim + 0.00000518 < 3.831717424,
      f"k+5.18e-6 = {k_claim + 0.00000518:.9f}")

print("=== P3.F: A045761 asymptotic brackets (OEIS live data) ===")
try:
    req = urllib.request.Request("https://api.oeis.org/search?q=id%3AA045761&fmt=json", headers={"User-Agent": "probe/1.0"})
    with urllib.request.urlopen(req, timeout=30) as r:
        data = json.loads(r.read().decode())
    res = data["results"][0]
    nums = [int(x) for x in res["data"].split(",") if x.strip()]
    n0 = res.get("offset", "1,1").split(",")[0]
    n0 = int(n0)
    a = {n0 + i: v for i, v in enumerate(nums)}
    ns = sorted(a)
    # estimate lambda from ratios a_{n+1}/a_n -> 1/lambda
    ratios = [a[ns[i+1]] / a[ns[i]] for i in range(len(ns) - 1) if a[ns[i]] != 0]
    lam_est = 1.0 / ratios[-1]
    # estimate C from lambda^n a_n / n^{-3/2} at large n
    nlast = ns[-1]
    C_est = (lam_est ** nlast) * a[nlast] * (nlast ** 1.5)
    lo_l, hi_l = 0.39952466709, 0.39952466711
    lo_c, hi_c = 0.34042335, 0.34043470
    check(f"A045761: lambda estimate {lam_est:.11f} in claimed bracket ({lo_l}, {hi_l})",
          lo_l < lam_est < hi_l, f"lam_est={lam_est:.11f} from last ratio; terms={len(nums)}")
    check(f"A045761: C estimate {C_est:.8f} in claimed bracket ({lo_c}, {hi_c})",
          lo_c < C_est < hi_c, f"C_est={C_est:.8f} at n={nlast}")
    # trend check: lambda^n a_n n^{3/2} should converge (O(n^-2) error claim)
    vals = [(lam_est ** n) * a[n] * (n ** 1.5) for n in ns[-5:]]
    check("A045761: lambda^n a_n n^{3/2} stabilizing at large n (O(n^-2) claim consistent)",
          max(vals) - min(vals) < 0.01 * abs(sum(vals)/len(vals)), f"last 5 values: {[f'{v:.6f}' for v in vals]}")
except Exception as e:
    check("A045761 OEIS fetch", False, f"SKIP/FAIL {type(e).__name__}: {e}")

print("=== P3.G: Green-Klee Dottie-number ratio ===")
lo, hi = 0.0, 1.0
for _ in range(100):
    mid = (lo + hi) / 2
    if math.cos(mid) > mid: lo = mid
    else: hi = mid
a_dottie = (lo + hi) / 2
check("Dottie number a = cos(a) ~ 0.7390851332", abs(a_dottie - 0.7390851332) < 1e-9, f"a={a_dottie:.12f}")
check("1/(2a) = 0.676512 (claimed Green-Klee chord ratio)", abs(1 / (2 * a_dottie) - 0.676512) < 1e-6,
      f"1/(2a)={1/(2*a_dottie):.9f}")

print()
npass = sum(1 for _, c, _ in RESULTS if c)
print(f"TOTAL: {npass}/{len(RESULTS)} checks passed")
sys.exit(0 if npass == len(RESULTS) else 1)
