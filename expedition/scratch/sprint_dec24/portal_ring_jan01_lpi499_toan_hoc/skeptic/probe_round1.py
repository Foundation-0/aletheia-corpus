#!/usr/bin/env python3
"""Independent Law-5 probes for LPI-499 round 1. Pure stdlib. No neon imports."""
import cmath
import math
import random
from fractions import Fraction
from itertools import combinations, product

def det(M):
    n = len(M)
    A = [list(map(complex, row)) for row in M]
    # real/complex Gaussian elimination; return real part if imag residual is noise
    d = 1 + 0j
    for i in range(n):
        piv = max(range(i, n), key=lambda r: abs(A[r][i]))
        if abs(A[piv][i]) < 1e-14:
            return 0.0
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            d = -d
        d *= A[i][i]
        inv = 1 / A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] * inv
            for c in range(i, n):
                A[r][c] -= f * A[i][c]
    return d.real if abs(d.imag) < 1e-8 else d

def jacobi_eigs(S, sweeps=40):
    """Eigenvalues of a real symmetric matrix."""
    n = len(S)
    A = [row[:] for row in S]
    for _ in range(sweeps):
        p = q = 0
        m = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if abs(A[i][j]) > m:
                    m = abs(A[i][j])
                    p, q = i, j
        if m < 1e-15:
            break
        app, aqq, apq = A[p][p], A[q][q], A[p][q]
        tau = (aqq - app) / (2 * apq)
        t = math.copysign(1.0, tau) / (abs(tau) + math.sqrt(1 + tau * tau))
        c = 1 / math.sqrt(1 + t * t)
        s = t * c
        for k in range(n):
            aik, aqk = A[k][p], A[k][q]
            A[k][p] = c * aik - s * aqk
            A[k][q] = s * aik + c * aqk
        for k in range(n):
            A[p][k] = A[k][p]
            A[q][k] = A[k][q]
        A[p][p] = c * c * app - 2 * s * c * apq + s * s * aqq
        A[q][q] = s * s * app + 2 * s * c * apq + c * c * aqq
        A[p][q] = A[q][p] = 0.0
    return sorted(A[i][i] for i in range(n))

def herm_eigs(M):
    tr = (M[0][0] + M[1][1] + M[2][2]).real
    e2 = ((M[0][0] * M[1][1] - M[0][1] * M[1][0])
          + (M[0][0] * M[2][2] - M[0][2] * M[2][0])
          + (M[1][1] * M[2][2] - M[1][2] * M[2][1])).real
    detv = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])).real
    p = tr / 3.0
    q = (tr * tr - 3 * e2) / 9.0
    r = (2 * tr ** 3 - 9 * tr * e2 + 27 * detv) / 54.0
    sq = math.sqrt(max(0.0, q))
    cv = 0.0 if sq < 1e-15 else max(-1.0, min(1.0, r / (sq ** 3)))
    th = math.acos(cv) / 3.0
    return sorted(p + 2 * sq * math.cos(th + 2 * math.pi * k / 3.0) for k in range(3))

def outer(g):
    return [[g[i] * g[j].conjugate() for j in range(3)] for i in range(3)]

def ip(a, b):
    return sum(a[k].conjugate() * b[k] for k in range(len(a)))

def frob(A, B):
    return sum((A[i][j].conjugate() * B[i][j]).real for i in range(3) for j in range(3))

def herm_coords(M):
    """9 real coords: sym 6 then skew 3 (Im off-diag 01, 02, 12)."""
    return [
        M[0][0].real, M[1][1].real, M[2][2].real,
        M[0][1].real, M[0][2].real, M[1][2].real,
        M[0][1].imag, M[0][2].imag, M[1][2].imag,
    ]

def gram_rank(cols):
    """Rank of real vectors via Gram eigenvalues."""
    n = len(cols)
    G = [[sum(cols[a][k] * cols[b][k] for k in range(len(cols[0]))) for b in range(n)] for a in range(n)]
    ev = jacobi_eigs(G)
    return sum(1 for x in ev if x > 1e-8), ev

print("=" * 72)
print("TEST A  trine / Hesse / real window chart / Veronese identity")
print("=" * 72)
w = cmath.exp(2j * math.pi / 3)
s2 = math.sqrt(2)
trine = [
    (s2, 0j, 1 + 0j), (s2, 0j, w), (s2, 0j, w * w),
    (0j, s2, 1 + 0j), (0j, s2, w), (0j, s2, w * w),
]
atoms = [outer(g) for g in trine]
# Parseval sum (1/6) |g><g| = I
acc = [[0j] * 3 for _ in range(3)]
for A in atoms:
    for i in range(3):
        for j in range(3):
            acc[i][j] += A[i][j] / 6
perr = max(abs(acc[i][j] - (1 if i == j else 0)) for i in range(3) for j in range(3))
lmins = []
for C in combinations(range(6), 3):
    S = [[sum(atoms[c][i][j] for c in C) for j in range(3)] for i in range(3)]
    lmins.append(herm_eigs(S)[0])
max_lmin = max(lmins)
chart_design = (max_lmin - 1) / 6
kernel = (2 - math.sqrt(5)) / 6
print(f"parseval_err {perr:.3e}")
print(f"max lambda_min(S_C) {max_lmin:.12f}  exact 3-sqrt5 {3-math.sqrt(5):.12f}")
print(f"design-side (lambda-1)/6 {chart_design:.12f}")
print(f"kernel windowChartValue (2-sqrt5)/6 {kernel:.12f}")
print(f"README -0.0137 delta vs kernel {abs(-0.0137 - kernel):.6f}")
print(f"mis-scale (2-sqrt5)/18 {-kernel/3:.12f}  (not -0.0137)")

# Proper chart: P = V* V, columns sqrt(w) g, w=1/6
sw = math.sqrt(1 / 6)
cols = [[sw * g[r] for g in trine] for r in range(3)]  # 3 x 6
P = [[sum(cols[r][i].conjugate() * cols[r][j] for r in range(3)) for j in range(6)] for i in range(6)]
# P should be Hermitian idempotent trace 3
trP = sum(P[i][i].real for i in range(6))
idem = 0.0
for i in range(6):
    for j in range(6):
        vij = sum(P[i][k] * P[k][j] for k in range(6))
        idem = max(idem, abs(vij - P[i][j]))
wt = [1 / 6] * 6
chart_vals = []
for C in combinations(range(6), 3):
    idx = list(C)
    block = [[(P[idx[a]][idx[b]] - (wt[idx[a]] if a == b else 0)).real for b in range(3)] for a in range(3)]
    chart_vals.append(jacobi_eigs(block)[0])
print(f"trine chart P trace {trP:.6f} idem_err {idem:.3e}")
print(f"trine chart objective max_C lambda_min(W[C]) {max(chart_vals):.12f}")
print(f"  delta vs kernel {abs(max(chart_vals) - kernel):.3e}")

# Hesse SIC
omega = cmath.exp(2j * math.pi / 3)
hesse_unit = [
    (0, 1, -1), (0, omega, -omega ** 2), (0, omega ** 2, -omega),
    (-1, 0, 1), (-omega ** 2, 0, omega), (-omega, 0, omega ** 2),
    (1, -1, 0), (omega, -omega ** 2, 0), (omega ** 2, -omega, 0),
]
amp = math.sqrt(1.5)
hesse = [tuple(amp * z for z in v) for v in hesse_unit]
hatoms = [outer(g) for g in hesse]
hacc = [[0j] * 3 for _ in range(3)]
for A in hatoms:
    for i in range(3):
        for j in range(3):
            hacc[i][j] += A[i][j] / 9
herr = max(abs(hacc[i][j] - (1 if i == j else 0)) for i in range(3) for j in range(3))
hlmins = []
for C in combinations(range(9), 3):
    S = [[sum(hatoms[c][i][j] for c in C) for j in range(3)] for i in range(3)]
    hlmins.append(herm_eigs(S)[0])
hmax = max(hlmins)
hchart_side = (hmax - 1) / 9
# chart projection
hsw = math.sqrt(1 / 9)
hcols = [[hsw * g[r] for g in hesse] for r in range(3)]
HP = [[sum(hcols[r][i].conjugate() * hcols[r][j] for r in range(3)) for j in range(9)] for i in range(9)]
hchart = []
for C in combinations(range(9), 3):
    idx = list(C)
    block = [[(HP[idx[a]][idx[b]] - ((1 / 9) if a == b else 0)).real for b in range(3)] for a in range(3)]
    hchart.append(jacobi_eigs(block)[0])
print(f"hesse parseval_err {herr:.3e} max lambda_min {hmax:.8f} closed form {3*(1-math.cos(2*math.pi/9)):.8f}")
print(f"hesse (lambda-1)/9 {hchart_side:.8f}  chart objective {max(hchart):.8f}")
print(f"  delta vs README -0.0137: side {abs(hchart_side+0.0137):.6f} obj {abs(max(hchart)+0.0137):.6f}")

# Real window chart from ClassRouteCost
B = [
    [-1, -1, 1, 1, 1, 0],
    [-1, 0, -1, -1, 1, -1],
    [1, -1, 0, -1, 1, 1],
    [1, -1, -1, 1, 0, -1],
    [1, 1, 1, 0, 1, -1],
    [0, -1, 1, -1, -1, -1],
]
sq5 = math.sqrt(5)
WP = [[(0.5 if i == j else 0.0) + (sq5 / 10) * B[i][j] for j in range(6)] for i in range(6)]
Ww = [1 / 6 - sq5 / 30, 1 / 6 - sq5 / 30, 1 / 6 - sq5 / 30,
      1 / 6 + sq5 / 15, 1 / 6 + sq5 / 15, 1 / 6 - sq5 / 30]
# idempotence and trace
wtr = sum(WP[i][i] for i in range(6))
widem = 0.0
for i in range(6):
    for j in range(6):
        vij = sum(WP[i][k] * WP[k][j] for k in range(6))
        widem = max(widem, abs(vij - WP[i][j]))
wvals = []
active = [{0, 3, 5}, {0, 4, 5}, {1, 2, 3}, {1, 2, 4}]
active_vals = []
for C in combinations(range(6), 3):
    idx = list(C)
    block = [[WP[idx[a]][idx[b]] - (Ww[idx[a]] if a == b else 0) for b in range(3)] for a in range(3)]
    lv = jacobi_eigs(block)[0]
    wvals.append(lv)
    if set(C) in active:
        active_vals.append(lv)
print(f"REAL window chart trace {wtr:.6f} idem_err {widem:.3e} weight_sum {sum(Ww):.6f}")
print(f"  chart OBJECTIVE max lambda_min {max(wvals):.8f}")
print(f"  active-family lambda_min {[round(v, 8) for v in active_vals]}")
print(f"  kernel stationary level {kernel:.8f}  (NOT the objective if argmax fails)")

# Sign census of trine moduli
K = [[abs(ip(trine[i], trine[j])) ** 2 for j in range(6)] for i in range(6)]
print("K rounded", [[round(x) for x in row] for row in K])
mag = [[math.sqrt(max(0.0, K[i][j])) for j in range(6)] for i in range(6)]
free = [(i, j) for i in range(1, 6) for j in range(i + 1, 6)]
psd_n = rk3_n = 0
best = 1e99
fourth = []
for bits in product((-1.0, 1.0), repeat=10):
    G = [[0.0] * 6 for _ in range(6)]
    for i in range(6):
        G[i][i] = 3.0
    for j in range(1, 6):
        G[0][j] = G[j][0] = mag[0][j]
    for (i, j), s in zip(free, bits):
        G[i][j] = G[j][i] = s * mag[i][j]
    ev = jacobi_eigs(G)
    if ev[0] >= -1e-7:
        psd_n += 1
        # 4th-largest eigenvalue (index 2 of ascending? ascending: ev[0] smallest.
        # rank>3 means at least 4 eigs bounded away from 0. The 4 largest:
        gap = ev[2]  # third-smallest; if >0 then at least 4 positive? 
        # eigenvalues ascending. Number > 1e-6:
        rk = sum(1 for x in ev if x > 1e-6)
        fourth.append(ev[2])  # smallest among the top 4 if we count ev[2],ev[3],ev[4],ev[5]
        if rk <= 3:
            rk3_n += 1
        md4 = 0.0
        for idx in combinations(range(6), 4):
            sub = [[G[r][c] for c in idx] for r in idx]
            md4 = max(md4, abs(det(sub)))
        best = min(best, md4)
print(f"sign census PSD {psd_n}/1024  rank<=3 {rk3_n}/1024  min max|4x4| among PSD {best:.6f}")
print(f"  among PSD, min of 3rd-smallest eig (0 => rank<=3 possible) {min(fourth):.6e}")

# Bargmann on atoms 0,1,3
tau = ip(trine[0], trine[1]) * ip(trine[1], trine[3]) * ip(trine[3], trine[0])
mags = abs(ip(trine[0], trine[1])) * abs(ip(trine[1], trine[3])) * abs(ip(trine[3], trine[0]))
print(f"Bargmann tau_013 {tau.real:.6f}{tau.imag:+.6f}j  |product| {mags:.6f}  Re {tau.real:.3e}")

# Veronese
def pack(Ms):
    return [[frob(Ms[a], Ms[b]) for b in range(len(Ms))] for a in range(len(Ms))]

v7 = (1 / math.sqrt(2), 1 / math.sqrt(2), 0j)
M7 = [outer(v7)]
trine_M = [[ [atoms[c][i][j] / 3 for j in range(3)] for i in range(3)] for c in range(6)]
d_trine = det(pack(trine_M + M7))
phi = (1 + math.sqrt(5)) / 2
ico_raw = [(0, 1, phi), (0, 1, -phi), (1, phi, 0), (1, -phi, 0), (phi, 0, 1), (-phi, 0, 1)]
n2 = 1 + phi * phi
ico = [tuple(x / math.sqrt(n2) for x in v) for v in ico_raw]
ico_M = [outer(tuple(complex(x) for x in u)) for u in ico]
d_ico = det(pack(ico_M + [outer(v7)]))
# rank in Herm_9 and skew rank
coords = [herm_coords(M) for M in trine_M]
rk, evg = gram_rank(coords)
skew = [[c[6], c[7], c[8]] for c in coords]  # 6 vectors in R^3, as rows -> columns
skew_cols = [[skew[r][k] for r in range(6)] for k in range(3)]
# gram of 6 skew-rows in R^3
sk_rows = skew
Gsk = [[sum(sk_rows[a][t] * sk_rows[b][t] for t in range(3)) for b in range(6)] for a in range(6)]
ske = jacobi_eigs(Gsk)
skew_rank = sum(1 for x in ske if x > 1e-8)
sym_coords = [[c[0], c[1], c[2], c[3], c[4], c[5]] for c in coords]
rk_sym, _ = gram_rank(sym_coords)
print(f"det G7 trine+v7 {d_trine:.6f}   ico+v7 {d_ico:.3e}")
print(f"trine trace1 atoms: rank in Herm_9 {rk}  rank of sym parts {rk_sym}  skew-rank {skew_rank}")
print(f"  skew gram eigs {[round(x, 6) for x in ske]}")
# identity: 7 random real symmetric trace-free-ish matrices
random.seed(1)
randM = []
for _ in range(7):
    A = [[0j] * 3 for _ in range(3)]
    for i in range(3):
        A[i][i] = random.random()
        for j in range(i + 1, 3):
            x = random.random()
            A[i][j] = A[j][i] = x
    randM.append(A)
print(f"det G7 of 7 RANDOM real-symmetric matrices {det(pack(randM)):.3e}  (identity, not a cut)")
# v7 inside the trine span => det 0
# take the real-linear combination equal to sum of the 6
span_v = [[sum(trine_M[c][i][j] for c in range(6)) for j in range(3)] for i in range(3)]
print(f"det G7 trine + (sum of trine atoms) {det(pack(trine_M + [span_v])):.3e}  (direction-dependent)")
# field-blind Frobenius on spectrahedron
# centroid I/3 has ||F||^2 = 1/3 < 1, and is the convex combination of real rank-1 frames
I3 = [[(1 / 3 if i == j else 0) for j in range(3)] for i in range(3)]
print(f"||I/3||_F^2 {frob(I3, I3):.6f}  (<1, interior of the real spectrahedron; reverse-convex ||M||_F^2>=1 excludes it over BOTH fields)")

# real icosa chart objective
ico_c = [tuple(complex(x) for x in u) for u in ico]
# unit vectors, Parseval? sum |u><u| / ? icosahedral 6 vectors in R^3 are a tight frame
frame = [[0j] * 3 for _ in range(3)]
for u in ico_c:
    A = outer(u)
    for i in range(3):
        for j in range(3):
            frame[i][j] += A[i][j]
scale = frame[0][0].real  # should be equal diagonal
print(f"icosa sum |u><u| diag {[frame[i][i].real for i in range(3)]} off {frame[0][1].real:.3e}")
# weights so sum w |g><g| = I. If we set g = sqrt(scale) * u? sum |u><u| = (scale) I, so w_i=1/6 and g_i = u * sqrt(scale) gives sum (1/6)*scale |u><u| = I if scale/6 * scale_factor.
# sum_i |u_i><u_i| = s I, s=scale. Want sum (1/6) |g><g| = I with g = c u, so (1/6)*c^2 * s = 1 => c^2 = 6/s.
c_ico = math.sqrt(6 / scale)
ico_g = [tuple(c_ico * z for z in u) for u in ico_c]
isw = math.sqrt(1 / 6)
icols = [[isw * g[r] for g in ico_g] for r in range(3)]
IP = [[sum(icols[r][i].conjugate() * icols[r][j] for r in range(3)) for j in range(6)] for i in range(6)]
ivals = []
ilmins = []
iatoms = [outer(g) for g in ico_g]
for C in combinations(range(6), 3):
    idx = list(C)
    block = [[(IP[idx[a]][idx[b]] - ((1 / 6) if a == b else 0)).real for b in range(3)] for a in range(3)]
    ivals.append(jacobi_eigs(block)[0])
    S = [[sum(iatoms[c][i][j] for c in C) for j in range(3)] for i in range(3)]
    ilmins.append(herm_eigs(S)[0])
print(f"REAL icosa chart objective {max(ivals):.8f}  max lambda_min(S_C) {max(ilmins):.8f}  (dominating triple exists iff max>=1)")
d_ico_atoms = det(pack([[ [iatoms[c][i][j] / (c_ico ** 2) for j in range(3)] for i in range(3)] for c in range(6)] + [outer(v7)]))
print(f"det G7 real-icosa trace1 atoms + v7 {d_ico_atoms:.3e}")

print()
print("=" * 72)
print("TEST B  Somos-4 / Ngô δ / Newton / Vũ Hữu LUT storage floor")
print("=" * 72)
a1, a2, a3, a4, a6 = 1, -1, 1, 0, 0
b2 = a1 * a1 + 4 * a2
b4 = 2 * a4 + a1 * a3
b6 = a3 * a3 + 4 * a6
b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
Delta = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 + 9 * b2 * b4 * b6
print(f"Delta {Delta} b2 {b2} b4 {b4} b6 {b6} b8 {b8}")

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    # Euler
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

for p in (5, 7, 11, 13, 37, 53):
    pts = 1
    sing = []
    for x in range(p):
        for y in range(p):
            if (y * y + x * y + y - x ** 3 + x * x) % p == 0:
                pts += 1
                Fx = (y - 3 * x * x + 2 * x) % p
                Fy = (2 * y + x + 1) % p
                if Fx == 0 and Fy == 0:
                    sing.append((x, y))
    extra = ""
    if sing:
        x0, y0 = sing[0]
        # quadratic form v^2 + u v + (-3 x0 + 1) u^2
        cuu = (-3 * x0 + 1) % p
        # disc of v^2 + u v + cuu u^2 is 1 - 4 cuu
        disc = (1 - 4 * cuu) % p
        extra = f" cone v^2+uv+{cuu}u^2 disc {disc} legendre {legendre(disc, p)}"
    print(f"  p={p:2d} #E={pts:3d} sing={sing}{extra}")

# Somos-4
s = [1, 1, 1, 1]
for n in range(4, 40):
    num = s[n - 1] * s[n - 3] + s[n - 2] ** 2
    assert num % s[n - 4] == 0
    s.append(num // s[n - 4])
hits = [n for n, a in enumerate(s) if a % 53 == 0]
print(f"Somos-4 first zero mod 53 at n={hits[0] if hits else None}  a_n={s[hits[0]] if hits else None}")
print(f"  a_28={s[28]} mod53={s[28] % 53}")

# Newton already algebraic; print slopes
print("Newton hull [(0,0),(3,1),(4,4)] slopes 1/3 and 3 => v5=-1/3 x3, v5=-3 x1, unit disk 0")

# LUT
print("LUT 1/x on [1,2): exact-node interp vs uint16-node interp")
def measure(k, quant):
    N = 1 << k
    xs = [1 + i / N for i in range(N + 1)]
    if quant:
        # map (0.5, 1] onto uint16
        def q(y):
            t = round((y - 0.5) * 65535)
            t = 0 if t < 0 else (65535 if t > 65535 else t)
            return 0.5 + t / 65535
        ys = [q(1 / x) for x in xs]
    else:
        ys = [1 / x for x in xs]
    # sample 64 per bin
    err = 0.0
    for i in range(N):
        for s in range(64):
            x = xs[i] + (s + 0.5) / 64 * (xs[i + 1] - xs[i])
            t = (x - xs[i]) / (xs[i + 1] - xs[i])
            yhat = ys[i] * (1 - t) + ys[i + 1] * t
            err = max(err, abs(yhat - 1 / x))
    bound = 2 ** (-(2 * k + 2))
    bits = float("inf") if err == 0 else -math.log2(err)
    return err, bound, bits

for k in (4, 8, 10, 12):
    e_exact, bound, b_exact = measure(k, False)
    e_u16, _, b_u16 = measure(k, True)
    print(f"  k={k:2d} bytes_u16={2*(1<<k):5d}  bound {bound:.3e} ({-math.log2(bound):.1f}b)"
          f"  exact-node {e_exact:.3e} ({b_exact:.1f}b)  uint16-node {e_u16:.3e} ({b_u16:.1f}b)")

print("DONE")
