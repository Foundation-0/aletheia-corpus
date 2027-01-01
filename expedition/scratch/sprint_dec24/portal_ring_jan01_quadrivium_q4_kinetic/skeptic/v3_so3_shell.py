#!/usr/bin/env python3
"""Hurwitz norm-5^k shell, Jacobi r_4, snap floor, float32 drift, bit growth.

Independent of any other workstream. Float32 is IEEE-754 round-trip via struct.
"""

from __future__ import annotations

import math
import random
import struct
from fractions import Fraction

PI = math.pi


def f32(x):
    return struct.unpack("f", struct.pack("f", float(x)))[0]


def r4_formula(k):
    # Jacobi: r_4(n) = 8 * sum_{d|n, 4 doesn't divide d} d
    # n=5^k has no divisor divisible by 4, sum of divisors = (5^{k+1}-1)/4
    # r_4 = 8 * (5^{k+1}-1)/4 = 2*(5^{k+1}-1)
    return 2 * (5 ** (k + 1) - 1)


def count_r4(N):
    r = int(math.isqrt(N))
    cnt = 0
    for a in range(-r, r + 1):
        a2 = a * a
        for b in range(-r, r + 1):
            rem = N - a2 - b * b
            if rem < 0:
                continue
            rr = int(math.isqrt(rem))
            for c in range(-rr, rr + 1):
                dd = rem - c * c
                if dd < 0:
                    continue
                d = int(math.isqrt(dd))
                if d * d == dd:
                    cnt += 2 if d else 1
    return cnt


def quat_mul(q, p):
    a, b, c, d = q
    e, f, g, h = p
    return (
        a * e - b * f - c * g - d * h,
        a * f + b * e + c * h - d * g,
        a * g - b * h + c * e + d * f,
        a * h + b * g - c * f + d * e,
    )


def norm2(q):
    return q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3]


def shell_points(N):
    """Canonical hemisphere a>0 or first nonzero >0, so q and -q once each."""
    r = int(math.isqrt(N))
    pts = []
    for a in range(0, r + 1):
        for b in range(-r, r + 1):
            ab = a * a + b * b
            if ab > N:
                continue
            for c in range(-r, r + 1):
                rem = N - ab - c * c
                if rem < 0:
                    continue
                d0 = int(math.isqrt(rem))
                if d0 * d0 != rem:
                    continue
                ds = (0,) if d0 == 0 else (d0, -d0)
                for d in ds:
                    q = (a, b, c, d)
                    if a > 0 or (a == 0 and (b > 0 or (b == 0 and (c > 0 or (c == 0 and d > 0))))):
                        pts.append(q)
    return pts


def rot_angle(dot_abs, nrm):
    c = abs(dot_abs) / math.sqrt(nrm)
    if c > 1.0:
        c = 1.0
    # rotation angle between two unit quaternions is 2 acos(|dot|)
    return 2.0 * math.acos(c)


def haar_quat(rng):
    # Gaussian 4-vector is uniform on S^3
    xs = []
    while len(xs) < 4:
        u1 = rng.random()
        u2 = rng.random()
        r = math.sqrt(-2.0 * math.log(max(u1, 1e-300)))
        xs.append(r * math.cos(2 * PI * u2))
        if len(xs) < 4:
            xs.append(r * math.sin(2 * PI * u2))
    n = math.sqrt(sum(x * x for x in xs))
    return tuple(x / n for x in xs)


def snap_stats(pts, N, nsamp, seed):
    rng = random.Random(seed)
    angs = []
    sN = math.sqrt(N)
    for _ in range(nsamp):
        q = haar_quat(rng)
        best = 0.0
        for p in pts:
            dot = abs(q[0] * p[0] + q[1] * p[1] + q[2] * p[2] + q[3] * p[3])
            if dot > best:
                best = dot
        angs.append(rot_angle(best, N))
    angs.sort()
    mean = sum(angs) / len(angs)
    return mean, angs[len(angs) // 2], angs[-1], angs[0]


def min_nonzero_angle(pts, N):
    """Minimum rotation angle from the identity shell element, and global min pair
    for small shells. Identity is (sqrt(N),0,0,0) only when N is a perfect square
    of an integer with the rest zero — N=5^k is square iff k even: 5^{k/2}.
    """
    best_id = PI
    best_pair = PI
    # angle from the nearest integer point to (sqrt(N), 0, 0, 0), i.e. max real part
    max_abs_re = 0
    for p in pts:
        max_abs_re = max(max_abs_re, abs(p[0]))
    if max_abs_re * max_abs_re == N and all(p[0] != max_abs_re or p[1] or p[2] or p[3] for p in pts):
        pass
    # min angle to a pure-real quaternion of this norm, even if pure-real isn't on the shell
    # The shell's distance to the identity direction (1,0,0,0):
    best_dot = 0
    for p in pts:
        if abs(p[0]) > best_dot:
            best_dot = abs(p[0])
    ang_to_id = rot_angle(best_dot, N)
    # pairwise min on a subset if large
    m = len(pts)
    if m <= 800:
        for i in range(m):
            a = pts[i]
            for j in range(i + 1, m):
                b = pts[j]
                dot = abs(a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3])
                ang = rot_angle(dot, N * 1.0)  # |a|=|b|=sqrt(N), |dot|/(N) then *? 
                # rot_angle divides by sqrt(nrm) but here nrm should be |a|^2 *? 
                # I defined rot_angle(dot_abs, nrm) as 2 acos(dot/sqrt(nrm)).
                # For two vectors of norm_squared N, unit dot is dot_raw / N, and
                # sqrt(nrm) should be N, so pass nrm = N*N.
                ang = rot_angle(dot, float(N) * float(N))
                if 1e-12 < ang < best_pair:
                    best_pair = ang
    return ang_to_id, best_pair if m <= 800 else float("nan"), max_abs_re


def image_ez(q):
    a, b, c, d = q
    N = a * a + b * b + c * c + d * d
    return (
        2 * (b * d + a * c) / N,
        2 * (c * d - a * b) / N,
        (a * a - b * b - c * c + d * d) / N,
    )


def unique_ez(pts):
    """Image of e_z, dedup by rounding."""
    seen = {}
    for p in pts:
        v = image_ez(p)
        key = tuple(round(x, 10) for x in v)
        seen[key] = v
    return list(seen.values())


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def smul(s, a):
    return (s * a[0], s * a[1], s * a[2])


def nrm(a):
    return math.sqrt(dot(a, a))


def proj_tangent(p, s):
    d = dot(p, s)
    return (p[0] - d * s[0], p[1] - d * s[1], p[2] - d * s[2])


def maybe32(v, use32):
    if not use32:
        return v
    return (f32(v[0]), f32(v[1]), f32(v[2]))


def force_pendulum(s, use32):
    # V = -s_z, F = (0,0,1), tangent = F - (F·s) s
    fz = s[2]
    f = (-fz * s[0], -fz * s[1], 1.0 - fz * s[2])
    return maybe32(f, use32)


def drift_sphere(s, p, h, mode, use32):
    n = nrm(p)
    if n < 1e-18:
        return s, p
    th = n * h
    if mode == "rodrigues":
        c = math.cos(th)
        sn = math.sin(th)
        if use32:
            c, sn, th = f32(c), f32(sn), f32(th)
        ph = smul(1.0 / n, p)
        s2 = add(smul(c, s), smul(sn, ph))
        ph2 = add(smul(-sn, s), smul(c, ph))
        p2 = smul(n, ph2)
    elif mode == "cayley":
        # rotation vector w = axis * angle, axis = p/|p|, angle = |p|*h
        # Geodesic axis is s × p, not p. Cayley (I-K)(I+K)^{-1} ≈ I - 2K,
        # while exp(skew(theta*axis)) ≈ I + skew(theta*axis), so
        # K = skew(-tan(theta/2)*axis) with axis = normalize(s × p).
        axis = cross(s, p)
        an = nrm(axis)
        half = math.tan(0.5 * n * h)
        if use32:
            half = f32(half)
        w = smul(-half / an, axis)
        s2 = cayley_apply(s, w, use32)
        # parallel-transport the velocity by the same rotation
        p2 = cayley_apply(p, w, use32)
        p2 = proj_tangent(p2, s2)
    else:
        raise ValueError(mode)
    if use32:
        s2 = maybe32(s2, True)
        p2 = maybe32(p2, True)
    return s2, p2


def solve3(M, b):
    A = [list(row) + [b[i]] for i, row in enumerate(M)]
    for col in range(3):
        piv = max(range(col, 3), key=lambda r: abs(A[r][col]))
        A[col], A[piv] = A[piv], A[col]
        div = A[col][col]
        if abs(div) < 1e-30:
            raise ZeroDivisionError("cayley pole")
        for j in range(col, 4):
            A[col][j] /= div
        for r in range(3):
            if r == col:
                continue
            fac = A[r][col]
            for j in range(col, 4):
                A[r][j] -= fac * A[col][j]
    return (A[0][3], A[1][3], A[2][3])


def cayley_apply(s, w, use32):
    if use32:
        w = maybe32(w, True)
        s = maybe32(s, True)
    a, b, c = w
    Ip = (
        (1.0, -c, b),
        (c, 1.0, -a),
        (-b, a, 1.0),
    )
    y = solve3(Ip, s)
    # (I-K) y with K = skew(w)
    Im = (
        (1.0, c, -b),
        (-c, 1.0, a),
        (b, -a, 1.0),
    )
    out = (
        Im[0][0] * y[0] + Im[0][1] * y[1] + Im[0][2] * y[2],
        Im[1][0] * y[0] + Im[1][1] * y[1] + Im[1][2] * y[2],
        Im[2][0] * y[0] + Im[2][1] * y[1] + Im[2][2] * y[2],
    )
    return maybe32(out, use32)


def renorm(s, use32):
    n = nrm(s)
    out = smul(1.0 / n, s)
    return maybe32(out, use32)


def energy(s, p):
    return 0.5 * dot(p, p) - s[2]


def run_pendulum(mode, use32, renorm_s, steps, h, snap_dirs=None):
    s = (1.0, 0.0, 0.0)
    p = (0.0, 0.4, 0.15)
    p = proj_tangent(p, s)
    if use32:
        s, p = maybe32(s, True), maybe32(p, True)
    e0 = energy(s, p)
    emax = emin = e0
    max_norm_err = 0.0
    snap_ang = 0.0
    for _ in range(steps):
        f = force_pendulum(s, use32)
        p = add(p, smul(0.5 * h, f))
        if use32:
            p = maybe32(p, True)
        p = proj_tangent(p, s)
        s, p = drift_sphere(s, p, h, mode, use32)
        if snap_dirs is not None:
            best = -2.0
            chosen = s
            for v in snap_dirs:
                d = dot(s, v)
                if d > best:
                    best = d
                    chosen = v
            # angle between s and chosen
            c = max(-1.0, min(1.0, best / max(nrm(s), 1e-30)))
            snap_ang = max(snap_ang, math.acos(c))
            s = chosen
            p = proj_tangent(p, s)
        elif renorm_s:
            s = renorm(s, use32)
            p = proj_tangent(p, s)
        max_norm_err = max(max_norm_err, abs(nrm(s) - 1.0))
        f = force_pendulum(s, use32)
        p = add(p, smul(0.5 * h, f))
        if use32:
            p = maybe32(p, True)
        p = proj_tangent(p, s)
        e = energy(s, p)
        emax = max(emax, e)
        emin = min(emin, e)
    return {
        "e0": e0,
        "e_final": energy(s, p),
        "de": energy(s, p) - e0,
        "erange": emax - emin,
        "max_norm_err": max_norm_err,
        "max_snap_ang": snap_ang,
        "s": s,
    }


def bit_growth_quat(dq, Ts):
    q = (1, 0, 0, 0)
    out = []
    ti = 0
    for t in range(1, max(Ts) + 1):
        q = quat_mul(q, dq)
        if t == Ts[ti]:
            bits = max(abs(c).bit_length() for c in q)
            out.append((t, bits, norm2(q).bit_length()))
            ti += 1
            if ti == len(Ts):
                break
    return out


def cayley_bit_growth(Ts):
    """Compose a fixed rational Cayley step. Report denominator bit length."""
    # w = (1/5, 1/7, 1/11), det factor 1+|w|^2
    w = (Fraction(1, 5), Fraction(1, 7), Fraction(1, 11))
    a, b, c = w
    # R = (I-K)(I+K)^{-1} with exact fractions via solve
    Ip = (
        (Fraction(1), -c, b),
        (c, Fraction(1), -a),
        (-b, a, Fraction(1)),
    )

    def mat_vec(M, v):
        return tuple(sum(M[i][j] * v[j] for j in range(3)) for i in range(3))

    def solve_frac(M, bvec):
        A = [list(M[i]) + [bvec[i]] for i in range(3)]
        for col in range(3):
            piv = max(range(col, 3), key=lambda r: abs(A[r][col]))
            A[col], A[piv] = A[piv], A[col]
            div = A[col][col]
            for j in range(col, 4):
                A[col][j] /= div
            for r in range(3):
                if r == col:
                    continue
                fac = A[r][col]
                for j in range(col, 4):
                    A[r][j] -= fac * A[col][j]
        return (A[0][3], A[1][3], A[2][3])

    # Build R by applying the Cayley map to basis vectors
    cols = []
    Im_builder_w = w
    for e in ((Fraction(1), Fraction(0), Fraction(0)),
              (Fraction(0), Fraction(1), Fraction(0)),
              (Fraction(0), Fraction(0), Fraction(1))):
        y = solve_frac(Ip, e)
        aa, bb, cc = Im_builder_w
        Im = (
            (Fraction(1), cc, -bb),
            (-cc, Fraction(1), aa),
            (bb, -aa, Fraction(1)),
        )
        cols.append(mat_vec(Im, y))
    # R columns
    R = [[cols[0][i], cols[1][i], cols[2][i]] for i in range(3)]

    def mat_mul(A, B):
        return [
            [sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)]
            for i in range(3)
        ]

    def den_bits(A):
        bits = 0
        for row in A:
            for x in row:
                bits = max(bits, x.denominator.bit_length())
        return bits

    P = [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)]
    out = []
    ti = 0
    for t in range(1, max(Ts) + 1):
        P = mat_mul(P, R)
        if t == Ts[ti]:
            out.append((t, den_bits(P)))
            ti += 1
            if ti == len(Ts):
                break
    return out, den_bits(R)


def stereographic_check():
    u, v = 2.0, 0.0
    den = u * u + v * v + 1.0
    return (2 * u / den, 2 * v / den, (u * u + v * v - 1.0) / den)


def main():
    print("STEREOGRAPHIC (2,0) ->", stereographic_check(), "expected (0.8, 0, 0.6)")
    # quaternion whose third column is that point
    print("sample shell images of e_z at N=5:")
    for p in shell_points(5):
        print(" ", p, "->", tuple(round(x, 6) for x in image_ez(p)))

    print("\nr_4(5^k)")
    for k in range(0, 6):
        N = 5**k
        brute = count_r4(N)
        form = r4_formula(k)
        print(f"  k={k} N={N} brute={brute} formula={form} match={brute == form}")

    print("\nSNAP FLOOR (Haar samples, rotation angle radians)")
    for k in range(1, 5):
        N = 5**k
        pts = shell_points(N)
        mean, med, mx, mn = snap_stats(pts, N, 64 if k >= 4 else 128, 7 + k)
        ang_id, ang_pair, max_re = min_nonzero_angle(pts, N)
        print(
            f"  k={k} N={N} distinct_SO3={len(pts)} (r4/2={r4_formula(k)//2}) "
            f"snap_mean={mean:.5f} med={med:.5f} max={mx:.5f} min_sample={mn:.5f} "
            f"angle_to_id={ang_id:.5f} min_pair={ang_pair:.5f} max|Re|={max_re}"
        )

    print("\nBIT GROWTH unreduced quaternion product dq=(2,1,0,0) norm 5")
    for t, bits, nbits in bit_growth_quat((2, 1, 0, 0), [1, 2, 5, 10, 20, 40, 80]):
        print(f"  T={t:3d} component_bits={bits:4d} norm_bits={nbits:4d} formula_(T/2)log2(5)={0.5*t*math.log2(5):.2f}")

    print("\nBIT GROWTH exact rational Cayley composition")
    growth, step_bits = cayley_bit_growth([1, 2, 4, 8, 16])
    print(f"  one-step denominator bits={step_bits}")
    for t, bits in growth:
        print(f"  T={t:3d} denominator_bits={bits}")

    print("\nCAYLEY POLE mod 5: w=(2,0,0), det(I+K)=1+|w|^2=5 ≡ 0")
    w = (Fraction(2), Fraction(0), Fraction(0))
    det = 1 + w[0] ** 2 + w[1] ** 2 + w[2] ** 2
    print(f"  det(I+K)={det} mod5={int(det) % 5}")
    # norm non-invertible example
    q = (1, 4, 0, 0)
    print(f"  N(1,4,0,0)={norm2(q)} divisible by 17: {norm2(q) % 17 == 0}")
    print("  RNS channel p=5 cannot host this Cayley step; p=17 cannot invert this shell element.")

    print("\nPENDULUM energy / norm, h=0.02")
    steps_list = (500, 2000)
    # snap directories for k=2,3
    dirs = {}
    for k in (2, 3):
        dirs[k] = unique_ez(shell_points(5**k))
        print(f"  unique e_z images on shell k={k}: {len(dirs[k])}")
    for steps in steps_list:
        print(f"  steps={steps}")
        for label, mode, use32, ren, snap in (
            ("f64 Rodrigues", "rodrigues", False, True, None),
            ("f64 Rodrigues no-renorm", "rodrigues", False, False, None),
            ("f32 Rodrigues renorm", "rodrigues", True, True, None),
            ("f32 Rodrigues no-renorm", "rodrigues", True, False, None),
            ("f64 Cayley renorm", "cayley", False, True, None),
            ("f32 Cayley renorm", "cayley", True, True, None),
            ("f32 Cayley no-renorm", "cayley", True, False, None),
            ("f64 + snap k=2", "rodrigues", False, False, dirs[2]),
            ("f64 + snap k=3", "rodrigues", False, False, dirs[3]),
        ):
            r = run_pendulum(mode, use32, ren, steps, 0.02, snap)
            print(
                f"    {label:24s} dE={r['de']:+.3e} range={r['erange']:.3e} "
                f"max||s|-1|={r['max_norm_err']:.3e} max_snap_ang={r['max_snap_ang']:.3e}"
            )

    print("\nEULER TOP orthogonality, passenger R, L integrated in f64 body frame")
    euler_orthogonality()


def euler_orthogonality():
    I = (1.0, 1.6, 2.3)
    h = 0.01
    steps = 4000
    L = (0.3, 0.5, 0.8)

    def omega(L):
        return (L[0] / I[0], L[1] / I[1], L[2] / I[2])

    def energy_L(L):
        return 0.5 * (L[0] ** 2 / I[0] + L[1] ** 2 / I[1] + L[2] ** 2 / I[2])

    def step_L(L, hh):
        w = omega(L)
        # L_dot = L × w?  Standard Euler: I ω_dot = (Iω) × ω, and L=Iω so L_dot = L × ω
        return add(L, smul(hh, cross(L, w)))

    # reference L trajectory (RK2) stored at each step, shared
    Ls = [L]
    for _ in range(steps):
        k1 = cross(Ls[-1], omega(Ls[-1]))
        mid = add(Ls[-1], smul(0.5 * h, k1))
        k2 = cross(mid, omega(mid))
        Ls.append(add(Ls[-1], smul(h, k2)))
    e0 = energy_L(Ls[0])
    e_drift = max(abs(energy_L(L) - e0) for L in Ls)
    print(f"  RK2 body-L energy drift over {steps} steps: {e_drift:.3e} (R not in the loop)")

    def mat_id():
        return [[1.0 if i == j else 0.0 for j in range(3)] for i in range(3)]

    def mat_mul(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

    def mat_T_mul(A):
        # A^T A
        AT = [[A[j][i] for j in range(3)] for i in range(3)]
        return mat_mul(AT, A)

    def fro_dev(M):
        s = 0.0
        for i in range(3):
            for j in range(3):
                d = M[i][j] - (1.0 if i == j else 0.0)
                s += d * d
        return math.sqrt(s)

    def rod_matrix(w, use32):
        # columns = Rodrigues images of basis
        cols = []
        for e in ((1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0)):
            th = nrm(w)
            if th < 1e-18:
                cols.append(e)
                continue
            k = smul(1.0 / th, w)
            c = math.cos(th)
            sn = math.sin(th)
            # Rodrigues: v cos + (k×v) sin + k (k·v) (1-cos)
            term = add(add(smul(c, e), smul(sn, cross(k, e))), smul((1 - c) * dot(k, e), k))
            cols.append(maybe32(term, use32))
        return [[cols[0][i], cols[1][i], cols[2][i]] for i in range(3)]

    def apply_case(use32, renorm):
        R = mat_id()
        max_dev = 0.0
        for n in range(steps):
            w = smul(h, omega(Ls[n]))
            dR = rod_matrix(w, use32)
            R = mat_mul(R, dR)
            if use32:
                R = [[f32(R[i][j]) for j in range(3)] for i in range(3)]
            if renorm:
                # polar-ish: renorm columns then Gram-Schmidt
                cols = []
                for j in range(3):
                    col = (R[0][j], R[1][j], R[2][j])
                    for prev in cols:
                        col = add(col, smul(-dot(col, prev), prev))
                    col = smul(1.0 / nrm(col), col)
                    cols.append(maybe32(col, use32))
                R = [[cols[0][i], cols[1][i], cols[2][i]] for i in range(3)]
            dev = fro_dev(mat_T_mul(R))
            max_dev = max(max_dev, dev)
        return max_dev

    print(f"  f32 Rodrigues no renorm max ||R^T R - I||_F = {apply_case(True, False):.6e}")
    print(f"  f32 Rodrigues + GS renorm max ||R^T R - I||_F = {apply_case(True, True):.6e}")
    print(f"  f64 Rodrigues no renorm max ||R^T R - I||_F = {apply_case(False, False):.6e}")
    print("  Shell-snapped R is exactly orthogonal in exact arithmetic;")
    print("  its error is the angular floor above, not this float residual.")


if __name__ == "__main__":
    main()
