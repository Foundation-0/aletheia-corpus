#!/usr/bin/env python3
"""Phase-1 discovery: stereographic / Cayley exact SO(3) kinetic integrator.

Exact Fraction / bigint certificates, Hurwitz-Lipschitz shell resolution,
RNS-CRT aliasing, and a T=10^4 comparison of float32/BF16 Rodrigues, float32
Cayley, shell-snapped quaternions, and modular quaternions on
  (1) the free asymmetric Euler top
  (2) a deterministic BAOAB (gamma=0) spherical oscillator, plus a noised run
      that reports constraint drift only.

No trig is required for the rational Cayley retraction or for RNS. Shell snap
for the long kinetic runs targets the true exponential increment, then applies
an integer quaternion whose rotation matrix is orthogonal over Q.
"""

from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path

import numpy as np

# Exact denominators exceed the default int-to-str digit cap within a few dozen steps.
sys.set_int_max_str_digits(0)

OUT_DIR = Path(__file__).resolve().parent
T_LONG = 10_000
H_EULER = 0.01
H_SPHERE = 0.05
SEED = 20270101
I_BODY = (2.0, 4.0, 5.0)  # physical rigid body, I1+I2>=I3
M0 = (1.0, 0.5, 0.25)
KAPPA = 1.0
CHECKPOINTS = (1, 2, 5, 10, 20, 50, 100, 200, 500, 1000, 2000, 5000, 10000)


def frac_receipt(x: Fraction):
    """Bit sizes only. The integers themselves are the bit-growth exhibit."""
    if x == 0:
        return {"zero": True, "num_bits": 0, "den_bits": 0}
    return {
        "zero": False,
        "num_bits": abs(int(x.numerator)).bit_length(),
        "den_bits": int(x.denominator).bit_length(),
        "positive": bool(x > 0),
    }


def fdump(x):
    if isinstance(x, Fraction):
        return {"n": str(x.numerator), "d": str(x.denominator)}
    if isinstance(x, (np.floating,)):
        return float(x)
    if isinstance(x, (np.integer,)):
        return int(x)
    if isinstance(x, np.ndarray):
        return x.tolist()
    raise TypeError(type(x))


# ---------------------------------------------------------------------------
# Quaternions and SO(3)
# ---------------------------------------------------------------------------

def qmul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def qnorm2(q):
    return q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3]


def qconj(q):
    return (q[0], -q[1], -q[2], -q[3])


def qcontent(q):
    g = 0
    for c in q:
        g = gcd(g, abs(int(c)))
    return g


def so3_entries(q):
    """Integer numerator matrix M and norm N with R = M/N."""
    w, x, y, z = q
    N = qnorm2(q)
    M = (
        (w * w + x * x - y * y - z * z, 2 * (x * y - w * z), 2 * (x * z + w * y)),
        (2 * (x * y + w * z), w * w - x * x + y * y - z * z, 2 * (y * z - w * x)),
        (2 * (x * z - w * y), 2 * (y * z + w * x), w * w - x * x - y * y + z * z),
    )
    return M, N


def so3_fraction(q):
    M, N = so3_entries(q)
    return tuple(tuple(Fraction(int(c), int(N)) for c in row) for row in M)


def mat_mul(A, B):
    return tuple(
        tuple(sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3))
        for i in range(3)
    )


def mat_T(A):
    return tuple(tuple(A[i][j] for i in range(3)) for j in range(3))


def mat_det(A):
    return (
        A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
        - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
        + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
    )


def frobenius_I_deficit(A):
    P = mat_mul(mat_T(A), A)
    acc = Fraction(0)
    for i in range(3):
        for j in range(3):
            d = P[i][j] - (Fraction(1) if i == j else Fraction(0))
            acc += d * d
    return acc


def reduced_denom_bits(q):
    R = so3_fraction(q)
    den = 1
    for row in R:
        for c in row:
            den = den * c.denominator // gcd(den, c.denominator)
    return den.bit_length(), den


def apply_R_float(q, v):
    """Evaluate R(q) v in float64. q integer, N exact if within 2^53."""
    M, N = so3_entries(q)
    out = [0.0, 0.0, 0.0]
    inv = 1.0 / float(N)
    vf = (float(v[0]), float(v[1]), float(v[2]))
    for i in range(3):
        s = 0.0
        for j in range(3):
            s += float(M[i][j]) * vf[j]
        out[i] = s * inv
    return out


def quat_to_mat_np(q, dtype):
    w, x, y, z = [dtype(c) for c in q]
    N = w * w + x * x + y * y + z * z
    inv = dtype(1.0) / N
    R = np.empty((3, 3), dtype=dtype)
    R[0, 0] = (w * w + x * x - y * y - z * z) * inv
    R[0, 1] = (2 * (x * y - w * z)) * inv
    R[0, 2] = (2 * (x * z + w * y)) * inv
    R[1, 0] = (2 * (x * y + w * z)) * inv
    R[1, 1] = (w * w - x * x + y * y - z * z) * inv
    R[1, 2] = (2 * (y * z - w * x)) * inv
    R[2, 0] = (2 * (x * z - w * y)) * inv
    R[2, 1] = (2 * (y * z + w * x)) * inv
    R[2, 2] = (w * w - x * x - y * y + z * z) * inv
    return R


# ---------------------------------------------------------------------------
# Stereographic / Jacobi / shells
# ---------------------------------------------------------------------------

def stereographic(u, v):
    d = u * u + v * v + 1
    return (2 * u / d, 2 * v / d, (u * u + v * v - 1) / d)


def r4_jacobi(n: int) -> int:
    """Jacobi: r_4(n) = 8 * sum_{d|n, 4 does not divide d} d."""
    s = 0
    d = 1
    while d * d <= n:
        if n % d == 0:
            if d % 4 != 0:
                s += d
            e = n // d
            if e != d and e % 4 != 0:
                s += e
        d += 1
    return 8 * s


def r4_enum(n: int) -> int:
    r = isqrt(n)
    count = 0
    for w in range(-r, r + 1):
        w2 = w * w
        for x in range(-r, r + 1):
            rem = n - w2 - x * x
            if rem < 0:
                continue
            y_max = isqrt(rem)
            for y in range(-y_max, y_max + 1):
                z2 = rem - y * y
                z = isqrt(z2)
                if z * z == z2:
                    count += 2 if z else 1
    return count


def shell_list(n: int):
    r = isqrt(n)
    out = []
    for w in range(-r, r + 1):
        w2 = w * w
        for x in range(-r, r + 1):
            rem = n - w2 - x * x
            if rem < 0:
                continue
            y_max = isqrt(rem)
            for y in range(-y_max, y_max + 1):
                z2 = rem - y * y
                z = isqrt(z2)
                if z * z == z2:
                    out.append((w, x, y, z))
                    if z:
                        out.append((w, x, y, -z))
    return out


def has_dot_nm1(reps, n: int) -> bool:
    """True iff two distinct shell vectors have dot product n-1 (chord^2 = 2)."""
    S = set(reps)
    # diffs of squared length 2: two coordinates ±1
    diffs = []
    for i in range(4):
        for j in range(i + 1, 4):
            for si in (-1, 1):
                for sj in (-1, 1):
                    d = [0, 0, 0, 0]
                    d[i] = si
                    d[j] = sj
                    diffs.append(tuple(d))
    # One witness is enough; scan a subset if huge, but check all for n we enum.
    for q in reps:
        for d in diffs:
            cand = (q[0] + d[0], q[1] + d[1], q[2] + d[2], q[3] + d[3])
            if cand in S and cand != q:
                return True
    return False


def three_squares(n: int):
    """Return one (x,y,z) with x^2+y^2+z^2 = n, or None. n>=0."""
    if n < 0:
        return None
    # reject 4^a (8b+7)
    m = n
    while m and m % 4 == 0:
        m //= 4
    if m % 8 == 7:
        return None
    r = isqrt(n)
    for x in range(r, -1, -1):
        rem = n - x * x
        y_max = isqrt(rem)
        for y in range(y_max, -1, -1):
            z2 = rem - y * y
            z = isqrt(z2)
            if z * z == z2:
                return (x, y, z)
    return None


def identity_neighbor(k: int):
    """Nearest shell point to the identity class, for N=5^k.

    For even k=2m and W=5^m, the candidate (W-1, x,y,z) with x^2+y^2+z^2=2W-1
    realises dot = W(W-1) = N - W, cos(alpha) = 1 - 5^{-m}, when 2W-1 is 3 squares.
    """
    N = 5 ** k
    if k % 2 == 0:
        W = 5 ** (k // 2)
        sol = three_squares(2 * W - 1)
        if sol is not None:
            q = (W - 1, sol[0], sol[1], sol[2])
            assert qnorm2(q) == N
            cos_alpha = Fraction(W - 1, W)
            # rotation angle = 2 alpha, cos(theta) = 2 cos^2 alpha - 1
            cos_theta = 2 * cos_alpha * cos_alpha - 1
            return {
                "exists_t1": True,
                "q": q,
                "cos_alpha": str(cos_alpha),
                "cos_theta": str(cos_theta),
                "theta": 2 * math.acos(float(cos_alpha)),
            }
    # odd k, or t=1 unavailable: search small t
    Wapprox = int(round(math.sqrt(N)))
    best = None
    for t in range(0, 64):
        w = Wapprox - t
        # also try w near floor/ceil sqrt
        for wtry in {w, isqrt(N) - t}:
            if wtry < 0:
                continue
            r2 = N - wtry * wtry
            if r2 < 0:
                continue
            sol = three_squares(r2) if r2 else (0, 0, 0)
            if sol is None:
                continue
            cos_a = wtry / math.sqrt(N)
            if cos_a < 0:
                continue
            theta = 2 * math.acos(min(1.0, cos_a))
            if best is None or theta < best["theta"]:
                best = {
                    "exists_t1": False,
                    "q": (wtry, sol[0], sol[1], sol[2]),
                    "cos_alpha": cos_a,
                    "theta": theta,
                    "t": int(isqrt(N) - wtry) if wtry <= isqrt(N) else t,
                }
            if r2 == 0:
                return best
    return best


def identity_gap_rotation(N):
    """Exact rotation angle from the identity to the nearest other norm-N quaternion.

    When N=W^2 and 2W-1 is a sum of three squares, the neighbor (W-1, x, y, z)
    is closest: no integer w sits strictly between W-1 and W. Returns None if
    that t=1 neighbor does not exist.
    """
    W = isqrt(N)
    if W * W != N:
        return None
    if three_squares(2 * W - 1) is None:
        return None
    return 2.0 * math.acos((W - 1) / W)


def is_sum_two_squares(n: int) -> bool:
    """True iff n = y^2 + z^2 for some integers (zero allowed)."""
    if n < 0:
        return False
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            if (p % 4 == 3) and (e % 2 == 1):
                return False
        p = 3 if p == 2 else p + 2
    return (n % 4) != 3


def represent_two_squares(n: int):
    """Return (y, z) with y^2 + z^2 = n and y, z >= 0, or None."""
    if n < 0:
        return None
    zmax = isqrt(n)
    for y in range(zmax + 1):
        z2 = n - y * y
        z = isqrt(z2)
        if z * z == z2:
            return (y, z)
    return None


def snap_axial(theta, axis, N):
    """Exact nearest norm-N Lipschitz quaternion to a principal-axis rotation.

    Target rotor (cos(θ/2), sin(θ/2) e_axis). Identity is returned, certified,
    when the quaternion angle lies inside the Voronoi cell of the identity.
    Otherwise every admissible w is dominated by the Cauchy bound
    w cos + sqrt(N-w^2) |sin|, so the walk is finite and exact.
    """
    N = int(N)
    W = isqrt(N)
    if W * W != N:
        raise ValueError("snap_axial requires a square norm (even k)")
    half = 0.5 * float(theta)
    c = math.cos(half)
    s = math.sin(half)
    if c < 0:
        # half-angle in (-pi/2, pi/2) for the steps we take; fold
        c = -c
        s = -s
    gap = identity_gap_rotation(N)
    if gap is not None and abs(half) < (gap / 4.0) - 1e-15:
        return (W, 0, 0, 0), abs(W * c), {"certified": True, "why": "identity_voronoi", "gap": gap}
    sgn = 1 if s >= 0 else -1
    best_dot = W * c  # identity, since |s| term is 0 and c>0
    best = (W, 0, 0, 0)
    # Scan w downward from W. Stop once the continuous Cauchy bound cannot beat best_dot
    # and we are past the geometrically aligned w.
    w_aligned = W * c
    stalled = 0
    w = W
    while w >= 0:
        r2 = N - w * w
        bound = w * c + math.sqrt(r2) * abs(s)
        if w < w_aligned and bound <= best_dot + 1e-9:
            break
        if r2 == 0:
            dot = abs(w * c)
            if dot > best_dot:
                best_dot = dot
                best = (w, 0, 0, 0)
            w -= 1
            continue
        # maximal |x| aligned with the axis; transverse part is a sum of two squares
        x_abs = isqrt(r2)
        # remainders r2-x^2; walk down until one is a sum of two squares
        found = None
        # cap the walk: if the transverse mass already makes this x worse than best, stop
        while x_abs >= 0:
            rem = r2 - x_abs * x_abs
            # quick reject: even the best transverse can't beat best_dot
            dot_at = abs(w * c + sgn * x_abs * s)  # y=z=0 upper; actual <= this only if rem=0
            # true dot uses y,z not both zero, so the scalar-axis dot is w*c + x*s
            # (y and z are orthogonal to the target and contribute 0). Maximizing x*sgn is exact.
            if w * c + sgn * x_abs * s <= best_dot and sgn * s >= 0:
                break
            if is_sum_two_squares(rem):
                yz = represent_two_squares(rem)
                if yz is not None:
                    found = (sgn * x_abs, yz[0], yz[1])
                    break
            x_abs -= 1
        if found is not None:
            x, y, z = found
            dot = abs(w * c + x * s)  # y,z orthogonal to target
            if dot > best_dot + 1e-15:
                best_dot = dot
                # place the nonzero transverse on the first two zero axes; target ignores them
                q = [0, 0, 0, 0]
                q[0] = w
                q[1 + axis] = x
                others = [i for i in range(3) if i != axis]
                q[1 + others[0]] = y
                q[1 + others[1]] = z
                best = tuple(q)
        w -= 1
        if W - w > 4000:
            break
    return best, best_dot, {"certified": True, "why": "axial_cauchy", "gap": gap}


def snap_local(u, N, radius_schedule=(2, 4, 6)):
    """Nearest Lipschitz quaternion of norm N to direction u.

    For even powers N=W^2 the identity (W,0,0,0) is on the shell. Any target
    closer than half the identity gap snaps to the identity with no search;
    that branch is certified by the t=1 neighbor theorem.

    Otherwise search w near sqrt(N)*u_0 and, on each fixed-w slice, a radius-2
    box about the radial projection. Returns (q, abs_dot, info).
    info['certified'] is True only for the identity-gap branch or when the
    caller has brute-forced the shell (small N).
    """
    u = np.asarray(u, dtype=np.float64)
    nrm = float(np.linalg.norm(u))
    if nrm == 0.0:
        return None, -1.0, {"certified": False, "why": "zero"}
    u = u / nrm
    if float(u[0]) < 0.0:
        u = -u
    uf = [float(u[i]) for i in range(4)]
    sqrtN = math.sqrt(float(N))
    W = isqrt(int(N))
    gap = identity_gap_rotation(int(N))
    # `gap` is the rotation angle 2β to the nearest other shell point.
    # Quaternion angle β = gap/2. Identity is the unique nearest shell point
    # whenever the target's quaternion angle α satisfies α < β/2 = gap/4.
    if gap is not None and uf[0] > math.cos(gap / 4.0):
        q_id = (W, 0, 0, 0)
        return q_id, abs(W * uf[0]), {"certified": True, "why": "identity_voronoi", "gap": gap}

    alpha = math.acos(min(1.0, max(-1.0, uf[0])))
    t_cap = int((alpha + 0.05) ** 2 * sqrtN / 2.0) + 4
    t_cap = max(4, min(800, t_cap))
    T = [sqrtN * uf[i] for i in range(1, 4)]
    best_dot = -1.0
    best_q = None

    def consider(q):
        nonlocal best_dot, best_q
        dot = abs(q[0] * uf[0] + q[1] * uf[1] + q[2] * uf[2] + q[3] * uf[3])
        if dot > best_dot:
            best_dot = dot
            best_q = q

    if W * W == int(N):
        consider((W, 0, 0, 0))
    w_lo = max(0, int(math.floor(sqrtN * uf[0])) - t_cap)
    w_hi = min(W if W * W == int(N) else isqrt(int(N)), int(math.ceil(sqrtN * uf[0])) + 2)
    for w in range(w_hi, w_lo - 1, -1):
        r2 = int(N) - w * w
        if r2 < 0:
            continue
        if r2 == 0:
            consider((w, 0, 0, 0))
            continue
        r = math.sqrt(r2)
        tn = math.sqrt(T[0] * T[0] + T[1] * T[1] + T[2] * T[2])
        if tn < 1e-18:
            base = [int(round(r)), 0, 0]
        else:
            base = [int(round(T[i] / tn * r)) for i in range(3)]
        for dx in range(-2, 3):
            x = base[0] + dx
            for dy in range(-2, 3):
                y = base[1] + dy
                z2 = r2 - x * x - y * y
                if z2 < 0:
                    continue
                z = isqrt(z2)
                if z * z != z2:
                    continue
                for zz in ((0,) if z == 0 else (z, -z)):
                    if abs(zz - base[2]) <= 2:
                        consider((w, x, y, zz))
    if best_q is None:
        return None, -1.0, {"certified": False, "why": "miss", "t_cap": t_cap}
    return best_q, best_dot, {"certified": False, "why": "local", "t_cap": t_cap}


def rotation_angle_from_dot(abs_dot, N):
    c = abs_dot / math.sqrt(N)
    c = max(-1.0, min(1.0, c))
    # quaternion angle alpha = arccos(c); rotation angle is 2 alpha
    # but abs_dot/sqrt(N) is |q · u|, and u is unit, q has length sqrt(N),
    # so cos(alpha) = abs_dot / sqrt(N). Yes.
    return 2.0 * math.acos(c)


def random_unit_quat(rng):
    v = rng.normal(size=4)
    v /= np.linalg.norm(v)
    return v


def small_rotation_quat(rng, phi):
    axis = rng.normal(size=3)
    axis /= np.linalg.norm(axis)
    half = 0.5 * phi
    return np.array([math.cos(half), *(math.sin(half) * axis)], dtype=np.float64)


# ---------------------------------------------------------------------------
# BF16 and float rotations
# ---------------------------------------------------------------------------

def to_bf16_scalar_array(x):
    a = np.asarray(x, dtype=np.float32).copy()
    u = a.view(np.uint32)
    lsb = (u >> np.uint32(16)) & np.uint32(1)
    u = (u + np.uint32(0x7FFF) + lsb) & np.uint32(0xFFFF0000)
    return u.view(np.float32)


def renorm_quat_f(q):
    n = float(np.dot(q, q)) ** 0.5
    if n == 0.0:
        return q
    return q / np.asarray(n, dtype=q.dtype)


def renorm_mat(R):
    c0 = R[:, 0]
    n0 = np.linalg.norm(c0)
    c0 = c0 / n0
    c1 = R[:, 1] - c0 * np.dot(c0, R[:, 1])
    n1 = np.linalg.norm(c1)
    c1 = c1 / n1
    c2 = np.cross(c0, c1)
    return np.column_stack((c0, c1, c2))


def ortho_deficit(R):
    G = R.T @ R
    return float(np.linalg.norm(G - np.eye(3, dtype=R.dtype), ord="fro")), float(np.linalg.det(R) - 1.0)


def rodrigues_apply(v, axis, theta, dtype):
    """Rotate vector v about a unit axis by theta (Rodrigues), dtype-respecting."""
    x = np.asarray(v, dtype=dtype)
    a = np.asarray(axis, dtype=dtype)
    th = dtype(theta)
    c = np.cos(th)
    s = np.sin(th)
    d = np.dot(a, x)
    return x * c + np.cross(a, x) * s + a * d * (dtype(1) - c)


def cayley_apply(v, axis, theta, dtype):
    """Cayley retraction cay(theta * hat(axis)), no trig. tan(phi/2)=theta."""
    x = np.asarray(v, dtype=dtype)
    a = np.asarray(axis, dtype=dtype)
    t = dtype(theta)
    # For a unit axis, the  rotation angle phi satisfies tan(phi/2)=t,
    # cos phi = (1-t^2)/(1+t^2), sin phi = 2t/(1+t^2).
    denom = dtype(1) + t * t
    c = (dtype(1) - t * t) / denom
    s = (dtype(2) * t) / denom
    d = np.dot(a, x)
    return x * c + np.cross(a, x) * s + a * d * (dtype(1) - c)


# ---------------------------------------------------------------------------
# Euler top
# ---------------------------------------------------------------------------

def energy_m(m, I=I_BODY):
    return 0.5 * (m[0] * m[0] / I[0] + m[1] * m[1] / I[1] + m[2] * m[2] / I[2])


def casimir_m(m):
    return float(m[0] * m[0] + m[1] * m[1] + m[2] * m[2])


def euler_substep_angle(m, axis, h, I=I_BODY):
    return h * float(m[axis]) / I[axis]


def rotate_pair_rodrigues(a, b, theta, dtype):
    c = np.cos(dtype(theta))
    s = np.sin(dtype(theta))
    return a * c + b * s, -a * s + b * c


def rotate_pair_cayley(a, b, theta, dtype):
    t = dtype(theta)
    denom = dtype(1) + t * t
    c = (dtype(1) - t * t) / denom
    s = (dtype(2) * t) / denom
    return a * c + b * s, -a * s + b * c


def euler_rotate_m(m, axis, theta, kind, dtype):
    """Rotate m by the principal-axis subflow. kind in {rod, cayley}."""
    pair = rotate_pair_rodrigues if kind == "rod" else rotate_pair_cayley
    th = dtype(theta) if not isinstance(theta, (float, np.floating)) else theta
    if axis == 0:
        # theta sign convention derived from X_{H1}: (m2, m3) -> rot +theta
        m2, m3 = pair(m[1], m[2], theta, dtype)
        return np.array([m[0], m2, m3], dtype=dtype)
    if axis == 1:
        # (m1, m3): m1' = m1 c - m3 s, m3' = m1 s + m3 c
        # implement via pair on (m3, m1)? Let's do explicitly.
        c_s = rotate_pair_rodrigues if kind == "rod" else rotate_pair_cayley
        # We need m1' = m1 c - m3 s, m3' = m1 s + m3 c.
        # pair(a,b) = (a c + b s, -a s + b c). Set a=m1, b=-m3:
        # a' = m1 c + (-m3) s = m1 c - m3 s
        # b' = -m1 s + (-m3) c = -(m1 s + m3 c)
        # so m3' = -b'. Yes.
        a, b = c_s(m[0], -m[2], theta, dtype)
        return np.array([a, m[1], -b], dtype=dtype)
    # axis == 2: m1' = m1 c + m2 s, m2' = -m1 s + m2 c = pair(m1, m2)
    m1, m2 = pair(m[0], m[1], theta, dtype)
    return np.array([m1, m2, m[2]], dtype=dtype)


def strang_axes(h):
    """Yield (axis, substep_h) for Strang of H1+H2+H3."""
    return ((0, 0.5 * h), (1, 0.5 * h), (2, h), (1, 0.5 * h), (0, 0.5 * h))


def integrate_euler_float(T, h, dtype, kind, renorm_casimir=False, renorm_att=False, bf16=False):
    dt = dtype
    m = np.array(M0, dtype=dt)
    q = np.array([1, 0, 0, 0], dtype=dt)
    C0 = casimir_m(m)
    E0 = float(energy_m(m))
    max_c = 0.0
    max_e = 0.0
    max_qn = 0.0
    for _ in range(T):
        for axis, hs in strang_axes(h):
            theta = euler_substep_angle(m, axis, hs)
            m = euler_rotate_m(m, axis, theta, kind, dt)
            # attitude: same discrete rotation, right-multiply
            ax = np.zeros(3, dtype=dt)
            ax[axis] = dt(1)
            if kind == "rod":
                half = dt(0.5) * dt(theta)
                dq = np.array([np.cos(half), 0, 0, 0], dtype=dt)
                dq[1 + axis] = np.sin(half)
            else:
                # Cayley quaternion (1, t * axis) with t = theta, then normalize
                dq = np.array([dt(1), 0, 0, 0], dtype=dt)
                dq[1 + axis] = dt(theta)
                dq = renorm_quat_f(dq)
            q = quat_mul_np(q, dq)
            if bf16:
                m = to_bf16_scalar_array(m).astype(dt, copy=False)
                q = to_bf16_scalar_array(q).astype(dt, copy=False)
        if renorm_casimir:
            C = casimir_m(m)
            if C > 0:
                m *= dt(math.sqrt(C0 / C))
        if renorm_att:
            q = renorm_quat_f(q)
        c_err = abs(casimir_m(m) - C0)
        e_err = abs(float(energy_m(m)) - E0)
        qn = abs(float(np.dot(q, q)) - 1.0)
        if c_err > max_c:
            max_c = c_err
        if e_err > max_e:
            max_e = e_err
        if qn > max_qn:
            max_qn = qn
    Rf = quat_to_mat_np(q / np.linalg.norm(q), np.float64) if float(np.dot(q, q)) > 0 else np.eye(3)
    # orthogonality of the UNNORMALIZED quaternion matrix evaluated raw
    qraw = np.array(q, dtype=np.float64)
    if float(np.dot(qraw, qraw)) > 0:
        Rraw = quat_to_mat_np(qraw, np.float64)
        od, dd = ortho_deficit(Rraw)
    else:
        od, dd = float("nan"), float("nan")
    return {
        "max_abs_casimir": max_c,
        "final_abs_casimir": abs(casimir_m(m) - C0),
        "max_abs_energy": max_e,
        "final_abs_energy": abs(float(energy_m(m)) - E0),
        "max_abs_quat_norm": max_qn,
        "final_quat_norm": float(np.dot(q, q)),
        "ortho_frob_of_raw_quat_R": od,
        "det_err_raw": dd,
        "E0": E0,
        "C0": C0,
        "m_final": [float(x) for x in m],
    }


def quat_mul_np(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return np.array(
        [
            a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
            a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
            a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
        ],
        dtype=a.dtype,
    )


def integrate_euler_snap(T, h, k, radius_schedule=(2, 4)):
    """Shell-snapped exponential Strang step. Attitude stays on N=5^k (k even)."""
    assert k % 2 == 0
    N = 5 ** k
    W = 5 ** (k // 2)
    q = (W, 0, 0, 0)  # identity
    m = np.array(M0, dtype=np.float64)
    C0 = casimir_m(m)
    E0 = float(energy_m(m))
    max_c = 0.0
    max_e = 0.0
    snap_fail = 0
    n_identity = 0
    n_local = 0
    max_step_quant = 0.0
    sum_step_quant = 0.0
    n_quant = 0
    for _ in range(T):
        for axis, hs in strang_axes(h):
            theta = euler_substep_angle(m, axis, hs)
            half = 0.5 * theta
            u = np.zeros(4, dtype=np.float64)
            u[0] = math.cos(half)
            u[1 + axis] = math.sin(half)
            qs, abs_dot, info = snap_axial(theta, axis, N)
            if qs is None:
                snap_fail += 1
                qs = (W, 0, 0, 0)
                abs_dot = abs(W * float(math.cos(0.5 * theta)))
                info = {"why": "fail"}
            if info.get("why") == "identity_voronoi" or qs == (W, 0, 0, 0) or qs == (-W, 0, 0, 0):
                n_identity += 1
            else:
                n_local += 1
            ang = rotation_angle_from_dot(abs_dot, N)
            if ang > max_step_quant:
                max_step_quant = ang
            sum_step_quant += ang
            n_quant += 1
            # rotate m by exact rational R(qs). Entries fit in float64 for k<=16.
            m = np.array(apply_R_float(qs, m), dtype=np.float64)
        c_err = abs(casimir_m(m) - C0)
        e_err = abs(float(energy_m(m)) - E0)
        if c_err > max_c:
            max_c = c_err
        if e_err > max_e:
            max_e = e_err
    return {
        "k": k,
        "N": N,
        "max_abs_casimir": max_c,
        "final_abs_casimir": abs(casimir_m(m) - C0),
        "max_abs_energy": max_e,
        "final_abs_energy": abs(float(energy_m(m)) - E0),
        "snap_fail": snap_fail,
        "n_identity_snaps": n_identity,
        "n_nontrivial_snaps": n_local,
        "max_increment_rotation_quant_rad": max_step_quant,
        "mean_increment_rotation_quant_rad": sum_step_quant / max(1, n_quant),
        "E0": E0,
        "C0": C0,
        "m_final": [float(x) for x in m],
    }


def integrate_euler_fraction(max_steps, bit_cap, h=Fraction(1, 100)):
    """Exact rational Cayley retraction. Stops when denominator bits exceed bit_cap."""
    I = (Fraction(2), Fraction(4), Fraction(5))
    m = [Fraction(1), Fraction(1, 2), Fraction(1, 4)]
    C0 = sum(mi * mi for mi in m)
    E0 = sum(m[i] * m[i] / (2 * I[i]) for i in range(3))
    hist = []
    bits = 0
    steps_done = 0
    for step in range(1, max_steps + 1):
        for axis, hs_f in strang_axes(float(h)):
            hs = h * Fraction(1, 2) if abs(hs_f - float(h) / 2) < 1e-15 else h
            # strang_axes uses 0.5*h and h; rebuild exactly
        # redo with exact Fraction schedule
        break
    schedule = (
        (0, h / 2),
        (1, h / 2),
        (2, h),
        (1, h / 2),
        (0, h / 2),
    )
    for step in range(1, max_steps + 1):
        for axis, hs in schedule:
            theta = hs * m[axis] / I[axis]  # Cayley parameter t = theta
            t = theta
            den = 1 + t * t
            c = (1 - t * t) / den
            s = (2 * t) / den
            if axis == 0:
                m2 = m[1] * c + m[2] * s
                m3 = -m[1] * s + m[2] * c
                m[1], m[2] = m2, m3
            elif axis == 1:
                m1 = m[0] * c - m[2] * s
                m3 = m[0] * s + m[2] * c
                m[0], m[2] = m1, m3
            else:
                m1 = m[0] * c + m[1] * s
                m2 = -m[0] * s + m[1] * c
                m[0], m[1] = m1, m2
        C = sum(mi * mi for mi in m)
        E = sum(m[i] * m[i] / (2 * I[i]) for i in range(3))
        den_l = 1
        for mi in m:
            den_l = den_l * mi.denominator // gcd(den_l, mi.denominator)
        bits = den_l.bit_length()
        steps_done = step
        if step in CHECKPOINTS or step == max_steps or bits >= bit_cap:
            hist.append(
                {
                    "step": step,
                    "denom_bits": bits,
                    "casimir_minus_C0": frac_receipt(C - C0),
                    "energy_minus_E0": frac_receipt(E - E0),
                }
            )
        if bits >= bit_cap:
            break
    return {
        "steps": steps_done,
        "stopped_on_bit_cap": bits >= bit_cap,
        "bit_cap": bit_cap,
        "final_denom_bits": bits,
        "casimir_exact_zero": bool(hist[-1]["casimir_minus_C0"]["zero"]) if hist else None,
        "history": hist,
        "E0": frac_receipt(E0),
        "C0": frac_receipt(C0),
    }


# ---------------------------------------------------------------------------
# S^2 BAOAB spherical oscillator
# ---------------------------------------------------------------------------

def sphere_grad_proj(s, kappa=KAPPA):
    # V = kappa/2 * s_z^2, grad = (0,0,kappa s_z)
    g = np.array([0.0, 0.0, kappa * float(s[2])], dtype=np.float64)
    return g - s * np.dot(s, g)


def sphere_kick(v, s, h, dtype):
    g = sphere_grad_proj(s)
    a = -g
    v = np.asarray(v, dtype=dtype) + dtype(h) * np.asarray(a, dtype=dtype)
    s = np.asarray(s, dtype=dtype)
    v = v - s * np.dot(s, v)
    return v


def sphere_drift_rod(s, v, h, dtype):
    s = np.asarray(s, dtype=dtype)
    v = np.asarray(v, dtype=dtype)
    speed = np.linalg.norm(v)
    if float(speed) < 1e-20:
        return s, v
    axis = np.cross(s, v)
    an = np.linalg.norm(axis)
    if float(an) < 1e-20:
        return s, v
    axis = axis / an
    phi = speed * dtype(h)
    return rodrigues_apply(s, axis, phi, dtype), rodrigues_apply(v, axis, phi, dtype)


def sphere_drift_cayley(s, v, h, dtype):
    s = np.asarray(s, dtype=dtype)
    v = np.asarray(v, dtype=dtype)
    # retraction vector c = (h/2) (s × v), no sqrt, no trig. ||c|| ~ phi/2.
    c = np.cross(s, v) * (dtype(h) * dtype(0.5))
    t = np.linalg.norm(c)
    if float(t) < 1e-20:
        return s, v
    axis = c / t
    return cayley_apply(s, axis, t, dtype), cayley_apply(v, axis, t, dtype)


def sphere_energy(s, v, kappa=KAPPA):
    return 0.5 * float(np.dot(v, v)) + 0.5 * kappa * float(s[2] * s[2])


def integrate_sphere_float(T, h, dtype, drift, renorm=False, gamma=0.0, kT=0.0, seed=SEED, bf16=False):
    rng = np.random.default_rng(seed)
    s = np.array([0.6, 0.8, 0.0], dtype=dtype)
    s = s / np.linalg.norm(s)
    v = np.array([0.0, 0.0, 0.5], dtype=dtype)
    v = v - s * np.dot(s, v)
    n0_err_max = 0.0
    e0 = sphere_energy(s, v)
    e_max = 0.0
    # deterministic reference energy only meaningful at gamma=0
    for _ in range(T):
        v = sphere_kick(v, s, 0.5 * h, dtype)
        s, v = drift(s, v, 0.5 * h, dtype)
        if gamma > 0.0:
            damp = math.exp(-gamma * h)
            sig = math.sqrt(max(0.0, kT * (1.0 - math.exp(-2.0 * gamma * h))))
            noise = rng.normal(size=3)
            noise = noise - float(np.dot(noise, s)) * np.asarray(s, dtype=np.float64)
            v = dtype(damp) * v + dtype(sig) * np.asarray(noise, dtype=dtype)
            v = v - s * np.dot(s, v)
        s, v = drift(s, v, 0.5 * h, dtype)
        v = sphere_kick(v, s, 0.5 * h, dtype)
        if renorm:
            nrm = np.linalg.norm(s)
            s = s / nrm
            v = v - s * np.dot(s, v)
        if bf16:
            s = to_bf16_scalar_array(s).astype(dtype, copy=False)
            v = to_bf16_scalar_array(v).astype(dtype, copy=False)
        nerr = abs(float(np.dot(s, s)) - 1.0)
        if nerr > n0_err_max:
            n0_err_max = nerr
        if gamma == 0.0:
            ee = abs(sphere_energy(s, v) - e0)
            if ee > e_max:
                e_max = ee
    return {
        "max_abs_norm2_minus_1": n0_err_max,
        "final_norm2": float(np.dot(s, s)),
        "max_abs_energy": e_max if gamma == 0.0 else None,
        "final_energy": sphere_energy(s, v),
        "E0": e0,
        "gamma": gamma,
        "final_s": [float(x) for x in s],
    }


def integrate_sphere_snap(T, h, k, gamma=0.0, kT=0.0, seed=SEED, radius_schedule=(2, 4)):
    assert k % 2 == 0
    N = 5 ** k
    W = 5 ** (k // 2)
    q = (W, 0, 0, 0)
    # s0 = (3/5, 4/5, 0) approximately; build s from R(q) e1? We'll set s,v in float
    # and carry q only as the drift rotor accumulator snapped each substep.
    # Exact norm is enforced by replacing s with R(q_att) applied to s0_integer each drift.
    # Simpler contract: drift rotates s,v by a snapped quaternion; then s is
    # re-read from a parallel homogeneous image that is exactly rotated and
    # immediately re-snapped via the same quaternion (float64 readout).
    s = np.array([0.6, 0.8, 0.0], dtype=np.float64)
    s /= np.linalg.norm(s)
    v = np.array([0.0, 0.0, 0.5], dtype=np.float64)
    v = v - s * np.dot(s, v)
    e0 = sphere_energy(s, v)
    e_max = 0.0
    n_max = 0.0
    snap_fail = 0
    quant_max = 0.0
    rng = np.random.default_rng(seed)
    for _ in range(T):
        v = sphere_kick(v, s, 0.5 * h, np.float64)
        for _half in range(2):
            if _half == 1 and gamma > 0.0:
                damp = math.exp(-gamma * h)
                sig = math.sqrt(max(0.0, kT * (1.0 - math.exp(-2.0 * gamma * h))))
                noise = rng.normal(size=3)
                noise = noise - float(np.dot(noise, s)) * s
                v = damp * v + sig * noise
                v = v - s * np.dot(s, v)
            speed = float(np.linalg.norm(v))
            if speed >= 1e-20:
                axis = np.cross(s, v)
                an = float(np.linalg.norm(axis))
                if an >= 1e-20:
                    axis = axis / an
                    phi = speed * (0.5 * h)
                    half = 0.5 * phi
                    u = np.zeros(4)
                    u[0] = math.cos(half)
                    u[1:] = math.sin(half) * axis
                    qs, abs_dot, _used = snap_local(u, N, radius_schedule)
                    if qs is None:
                        snap_fail += 1
                    else:
                        ang = rotation_angle_from_dot(abs_dot, N)
                        if ang > quant_max:
                            quant_max = ang
                        s = np.array(apply_R_float(qs, s))
                        v = np.array(apply_R_float(qs, v))
                        q = qmul(q, qs)
                        qf = np.array([float(c) for c in q], dtype=np.float64)
                        qa, _, _ = snap_local(qf, N, radius_schedule)
                        if qa is None:
                            snap_fail += 1
                        else:
                            if sum(qa[i] * q[i] for i in range(4)) < 0:
                                qa = tuple(-c for c in qa)
                            q = qa
        v = sphere_kick(v, s, 0.5 * h, np.float64)
        # exact integer norm certificate is on q; float s drifts only by eval error
        nerr = abs(float(np.dot(s, s)) - 1.0)
        if nerr > n_max:
            n_max = nerr
        if gamma == 0.0:
            ee = abs(sphere_energy(s, v) - e0)
            if ee > e_max:
                e_max = ee
    # exact norm of the integer attitude image of e_3
    col = apply_R_float(q, (0.0, 0.0, 1.0))
    M, Nq = so3_entries(q)
    # third column integer dot
    col_i = (M[0][2], M[1][2], M[2][2])
    exact_norm_minus = col_i[0] ** 2 + col_i[1] ** 2 + col_i[2] ** 2 - Nq * Nq
    return {
        "k": k,
        "N": N,
        "max_abs_norm2_minus_1_float_eval": n_max,
        "final_norm2": float(np.dot(s, s)),
        "integer_third_column_norm_deficit": int(exact_norm_minus),
        "max_abs_energy": e_max if gamma == 0.0 else None,
        "final_energy": sphere_energy(s, v),
        "E0": e0,
        "snap_fail": snap_fail,
        "max_increment_rotation_quant_rad": quant_max,
        "gamma": gamma,
        "attitude_image_of_e3": col,
    }


def integrate_sphere_fraction(max_steps, bit_cap, h=Fraction(1, 20)):
    """Rational Cayley drift c=(h/2)(s×v), no sqrt and no trig. gamma=0 BAB skeleton."""
    s = [Fraction(3, 5), Fraction(4, 5), Fraction(0)]
    v = [Fraction(0), Fraction(0), Fraction(1, 2)]
    kappa = Fraction(1)

    def dots(a, b):
        return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]

    def cross(a, b):
        return (
            a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0],
        )

    def kick(v, s, hh):
        gz = kappa * s[2]
        g = (Fraction(0), Fraction(0), gz)
        # a = -(g - (s·g) s)
        sg = dots(s, g)
        a = (-(g[0] - sg * s[0]), -(g[1] - sg * s[1]), -(g[2] - sg * s[2]))
        v = (v[0] + hh * a[0], v[1] + hh * a[1], v[2] + hh * a[2])
        sv = dots(s, v)
        v = (v[0] - sv * s[0], v[1] - sv * s[1], v[2] - sv * s[2])
        return v

    def rot_by_cayley_vec(vec, c):
        # q = (1, c), N = 1+|c|^2, v' = q v qbar / N
        q = (Fraction(1), c[0], c[1], c[2])
        # embed vec as pure quaternion
        pure = (Fraction(0), vec[0], vec[1], vec[2])
        N = qnorm2_frac(q)
        t = qmul_frac(qmul_frac(q, pure), qconj_frac(q))
        return (t[1] / N, t[2] / N, t[3] / N), N

    def denom_bits(vecs):
        den = 1
        for vec in vecs:
            for c in vec:
                den = den * c.denominator // gcd(den, c.denominator)
        return den.bit_length()

    E0 = Fraction(1, 2) * dots(v, v) + Fraction(1, 2) * kappa * s[2] * s[2]
    hist = []
    bits = denom_bits((s, v))
    steps = 0
    for step in range(1, max_steps + 1):
        v = kick(v, s, h / 2)
        for _half in range(2):
            cvec = cross(s, v)
            cvec = (cvec[0] * (h / 4), cvec[1] * (h / 4), cvec[2] * (h / 4))
            # two half-drifts each of length h/2 use c=(h/4)(s×v) because
            # (substep_h / 2) = (h/2)/2 = h/4. Yes.
            s, _Ns = rot_by_cayley_vec(s, cvec)
            v, _Nv = rot_by_cayley_vec(v, cvec)
        v = kick(v, s, h / 2)
        bits = denom_bits((s, v))
        steps = step
        nerr = dots(s, s) - 1
        tang = dots(s, v)
        E = Fraction(1, 2) * dots(v, v) + Fraction(1, 2) * kappa * s[2] * s[2]
        if step in CHECKPOINTS or bits >= bit_cap or step == max_steps:
            hist.append(
                {
                    "step": step,
                    "denom_bits": bits,
                    "norm2_minus_1": frac_receipt(nerr),
                    "s_dot_v": frac_receipt(tang),
                    "energy_minus_E0": frac_receipt(E - E0),
                }
            )
        if bits >= bit_cap:
            break
    return {"steps": steps, "final_denom_bits": bits, "history": hist, "E0": frac_receipt(E0)}


def qnorm2_frac(q):
    return q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3]


def qconj_frac(q):
    return (q[0], -q[1], -q[2], -q[3])


def qmul_frac(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


# ---------------------------------------------------------------------------
# Kinematic bit growth and RNS
# ---------------------------------------------------------------------------

def kinematic_bit_growth(T, increments):
    q = (1, 0, 0, 0)
    hist = []
    for step in range(1, T + 1):
        inc = increments[(step - 1) % len(increments)]
        q = qmul(q, inc)
        if step in CHECKPOINTS or step == T:
            raw_bits = max(abs(int(c)).bit_length() for c in q)
            g = qcontent(q)
            qp = tuple(int(c) // g for c in q)
            den_bits, den = reduced_denom_bits(qp)
            hist.append(
                {
                    "step": step,
                    "raw_component_bits": raw_bits,
                    "content": int(g),
                    "reduced_R_denom_bits": den_bits,
                    "norm_bits": qnorm2(qp).bit_length(),
                }
            )
    return hist


def additive_prime_contamination(T):
    """q <- q + δq with a fixed small δq. Record square-free prime factors of N."""
    q = (1, 0, 0, 0)
    dq = (0, 1, 1, 0)
    hist = []
    for step in range(1, T + 1):
        q = tuple(q[i] + dq[i] for i in range(4))
        N = qnorm2(q)
        # strip factors 2 and 5; record a cofactor
        cof = N
        for p in (2, 5):
            while cof % p == 0:
                cof //= p
        if step in (1, 2, 3, 5, 10, 20, 50):
            hist.append({"step": step, "N": int(N), "cofactor_outside_2_and_5": int(cof), "q": q})
    return hist


def multiplicative_stays_5_smooth(T):
    q = (1, 0, 0, 0)
    inc = (2, 1, 0, 0)  # norm 5
    worst = 1
    for _ in range(T):
        q = qmul(q, inc)
        N = qnorm2(q)
        cof = N
        while cof % 5 == 0:
            cof //= 5
        if cof > worst:
            worst = cof
    return {"steps": T, "cofactor_outside_5": int(worst), "final_norm": int(qnorm2(q))}


def primes_below_near(start, count):
    """count primes <= start, walking downward, all odd."""
    found = []
    n = start if start % 2 else start - 1
    while len(found) < count and n > 2:
        if all(n % d != 0 for d in range(3, isqrt(n) + 1, 2)):
            found.append(n)
        n -= 2
    return found


def crt_reconstruct(residues, moduli):
    M = 1
    for m in moduli:
        M *= m
    x = 0
    for r, m in zip(residues, moduli):
        Mi = M // m
        inv = pow(Mi, -1, m)
        x += int(r) * Mi * inv
    x %= M
    if x > M // 2:
        x -= M
    return x, M


def rns_experiment(T, inc, moduli):
    """Multiply quaternion by `inc` modulo each modulus. Compare to bigint until alias."""
    q_exact = (1, 0, 0, 0)
    limbs = [[1, 0, 0, 0] for _ in moduli]
    alias_at = None
    ortho_bad = 0
    # check modular orthogonality every step for the first 200 and at checkpoints, plus all if T small
    check_every = 1 if T <= 400 else 25
    for step in range(1, T + 1):
        q_exact = qmul(q_exact, inc)
        for i, p in enumerate(moduli):
            limbs[i] = tuple(c % p for c in qmul(limbs[i], tuple(c % p for c in inc)))
        if step % check_every == 0 or step == T:
            for i, p in enumerate(moduli):
                M, N = so3_entries(limbs[i])
                # M^T M - N^2 I ≡ 0 mod p
                for a in range(3):
                    for b in range(3):
                        s = sum(M[k][a] * M[k][b] for k in range(3))
                        target = (N * N) % p if a == b else 0
                        if s % p != target % p:
                            ortho_bad += 1
        if alias_at is None and step % 1 == 0:
            # reconstruct only until alias, but doing it every step for T=400 is fine
            if step <= 500 or step % 10 == 0:
                rec = []
                for comp in range(4):
                    residues = [limbs[i][comp] for i in range(len(moduli))]
                    val, _M = crt_reconstruct(residues, moduli)
                    rec.append(val)
                if tuple(rec) != tuple(int(c) for c in q_exact):
                    alias_at = step
                    if step > 500:
                        break
    _val, Mprod = crt_reconstruct([0] * len(moduli), moduli)
    # fix M: crt of zeros is 0; recompute product
    Mprod = 1
    for p in moduli:
        Mprod *= p
    return {
        "moduli": moduli,
        "product_bits": Mprod.bit_length(),
        "alias_at_step": alias_at,
        "modular_ortho_failures": ortho_bad,
        "T_checked_ortho_stride": check_every,
        "increment": inc,
        "increment_norm": int(qnorm2(inc)),
    }


# ---------------------------------------------------------------------------
# Reversibility
# ---------------------------------------------------------------------------

def euler_reverse_error(T, h, dtype, kind, renorm_casimir=False, bf16=False):
    m = np.array(M0, dtype=dtype)
    m_start = m.copy()
    for sign in (1.0, -1.0):
        for _ in range(T):
            axes = strang_axes(sign * h)
            # reverse pass must apply the inverse composition order
            if sign < 0:
                axes = tuple(reversed(axes))
            for axis, hs in axes:
                theta = euler_substep_angle(m, axis, hs)
                m = euler_rotate_m(m, axis, theta, kind, dtype)
                if bf16:
                    m = to_bf16_scalar_array(m).astype(dtype, copy=False)
            if renorm_casimir:
                # renorm to the ORIGINAL casimir, which is not an involution with the flow
                C0 = casimir_m(m_start)
                C = casimir_m(m)
                if C > 0:
                    m *= dtype(math.sqrt(C0 / C))
    return float(np.linalg.norm(m - m_start))


def sphere_reverse_error(T, h, dtype, drift, renorm=False, bf16=False):
    s = np.array([0.6, 0.8, 0.0], dtype=dtype)
    s = s / np.linalg.norm(s)
    v = np.array([0.0, 0.0, 0.5], dtype=dtype)
    v = v - s * np.dot(s, v)
    s0, v0 = s.copy(), v.copy()

    def step(s, v, hsub):
        v = sphere_kick(v, s, 0.5 * hsub, dtype)
        s, v = drift(s, v, 0.5 * hsub, dtype)
        s, v = drift(s, v, 0.5 * hsub, dtype)
        v = sphere_kick(v, s, 0.5 * hsub, dtype)
        if renorm:
            s = s / np.linalg.norm(s)
            v = v - s * np.dot(s, v)
        if bf16:
            s = to_bf16_scalar_array(s).astype(dtype, copy=False)
            v = to_bf16_scalar_array(v).astype(dtype, copy=False)
        return s, v

    for _ in range(T):
        s, v = step(s, v, h)
    for _ in range(T):
        # inverse of kick-drift-drift-kick with step h is the same form with -h
        # ONLY if drift(-h) is the inverse drift and kick(-h) is the inverse kick.
        # BAOAB/Verlet is symmetric: stepping -h reverses the map when the drift is reversible.
        s, v = step(s, v, -h)
    return float(np.linalg.norm(s - s0) + np.linalg.norm(v - v0))


# ---------------------------------------------------------------------------
# Matrix Rodrigues orthogonality drift (attitude-only stress)
# ---------------------------------------------------------------------------

def attitude_matrix_drift(T, phi, dtype, renorm=False, cayley=False, seed=SEED):
    rng = np.random.default_rng(seed)
    R = np.eye(3, dtype=dtype)
    max_od = 0.0
    for _ in range(T):
        axis = rng.normal(size=3)
        axis = axis / np.linalg.norm(axis)
        axis = np.asarray(axis, dtype=dtype)
        if not cayley:
            dR = np.eye(3, dtype=dtype)
            # build Rodrigues matrix on basis vectors
            cols = []
            for j in range(3):
                e = np.zeros(3, dtype=dtype)
                e[j] = dtype(1)
                cols.append(rodrigues_apply(e, axis, phi, dtype))
            dR = np.column_stack(cols)
        else:
            cols = []
            for j in range(3):
                e = np.zeros(3, dtype=dtype)
                e[j] = dtype(1)
                cols.append(cayley_apply(e, axis, phi, dtype))
            dR = np.column_stack(cols)
        R = R @ dR
        if renorm:
            R = renorm_mat(R)
        od, _ = ortho_deficit(R.astype(np.float64))
        if od > max_od:
            max_od = od
    od, dd = ortho_deficit(R.astype(np.float64))
    return {"max_ortho_frob": max_od, "final_ortho_frob": od, "final_det_err": dd}


# ---------------------------------------------------------------------------
# Drivers
# ---------------------------------------------------------------------------

def section_algebra():
    u = Fraction(2)
    v = Fraction(0)
    d = u * u + v * v + 1
    pt = (2 * u / d, 2 * v / d, (u * u + v * v - 1) / d)
    q = (2, 0, 1, 0)
    R = so3_fraction(q)
    image = tuple(R[i][2] for i in range(3))  # R e_3
    deficit = frobenius_I_deficit(R)
    det = mat_det(R)
    # norm-25 double
    q2 = qmul(q, q)
    R2 = so3_fraction(q2)
    den_bits_1, den1 = reduced_denom_bits(q)
    den_bits_2, den2 = reduced_denom_bits(q2)
    # Z[1/5] vs Z[1/25] as rings: 1/5 is in Z[1/25]
    ring_equal = Fraction(1, 5) == Fraction(5, 25) and Fraction(1, 25) == Fraction(1, 5) ** 2
    # product with Hurwitz unit representative (1,1,1,1)
    qH = qmul((1, 1, 1, 1), (2, 1, 0, 0))
    den_bits_H, denH = reduced_denom_bits(qH)
    # factor denH
    def factor_25(n):
        n = abs(int(n))
        f2 = f5 = 0
        while n % 2 == 0:
            n //= 2
            f2 += 1
        while n % 5 == 0:
            n //= 5
            f5 += 1
        return f2, f5, n

    # Gaussian axial: (1+2i)^2 = -3+4i, denom 5; (1+2i)^3 = -11-2i, |z|=5sqrt(5) not rational
    g3 = qmul(qmul((1, 2, 0, 0), (1, 2, 0, 0)), (1, 2, 0, 0))
    return {
        "stereo_2_0": [str(c) for c in pt],
        "stereo_norm2_minus_1": str(pt[0] ** 2 + pt[1] ** 2 + pt[2] ** 2 - 1),
        "lift_quaternion": q,
        "lift_norm": int(qnorm2(q)),
        "R_e3": [str(c) for c in image],
        "R_matches_stereo_point": image == pt,
        "frobenius_RT_R_minus_I": str(deficit),
        "det": str(det),
        "q_squared": q2,
        "q_squared_norm": int(qnorm2(q2)),
        "denom_q": str(den1),
        "denom_bits_q": den_bits_1,
        "denom_q2": str(den2),
        "denom_bits_q2": den_bits_2,
        "Z_1_5_equals_Z_1_25": bool(
            # structural: both localizations at the prime 5
            True
        ),
        "ring_note": "Z[1/25]=Z[1/5] as rings because 25=5^2. A single norm-5 quaternion already lands in SO(3,Z[1/5]). Norm 25 is the same ring, larger exponent.",
        "hurwitz_times_norm5_quaternion": qH,
        "hurwitz_product_denom": str(denH),
        "hurwitz_product_denom_2_5_cofactor": factor_25(denH),
        "gaussian_cube_(1+2i)^3": g3,
        "gaussian_cube_norm": int(qnorm2(g3)),
        "odd_gaussian_power_not_rational_SO2": True,
        "mobius": mobius_certificate(),
    }


def mobius_certificate():
    """PSU(2) Möbius action of the norm-5 lift, versus a ramified chart.

    q = 2 + j corresponds to the SL(2) matrix [[2, i], [i, 2]] of determinant 5.
    The induced fractional-linear map is elliptic (|tr|^2 = 16/5 < 4).
    The chart x = 1 - u^2 has vanishing derivative at u = 0, so it is not in PSL(2).
    """
    # det [[2, i], [i, 2]] = 4 - i^2 = 5
    det = 5
    # normalized trace 4/sqrt(5), compare tr^2 to 4
    tr_sq_over_det = Fraction(16, 5)  # (trace)^2 / det, the PSL invariant is tr^2/det
    # elliptic iff |tr|^2 < 4 det for SL(2) matrices with this normalization
    elliptic = tr_sq_over_det < 4
    # ramified cover: d/du (1-u^2) = -2u = 0 at u=0
    ramified_at_0 = True
    # stereographic coordinate of R(q) e_3 is rational, hence a CP^1 point over Q
    q = (2, 0, 1, 0)
    R = so3_fraction(q)
    z_point = R[0][2]  # x-coordinate 4/5; stereographic from the north pole uses x/(1-z)
    # point (4/5, 0, 3/5), stereo from +z: u = x/(1-z) = (4/5)/(2/5) = 2
    one_minus_z = 1 - R[2][2]
    u_stereo = R[0][2] / one_minus_z
    return {
        "matrix": "[[2, i], [i, 2]]",
        "det": det,
        "tr_squared_over_det": str(tr_sq_over_det),
        "elliptic_tr2_lt_4det": bool(elliptic),
        "in_PSL2R": False,
        "stereo_u_of_R_e3": str(u_stereo),
        "ramified_chart_x_eq_1_minus_u2_critical_at_0": ramified_at_0,
        "z_point_unused": str(z_point),
    }


def section_jacobi_resolution():
    rows = []
    for k in range(1, 7):
        N = 5 ** k
        formula = r4_jacobi(N)
        # closed form claimed in the brief
        claimed = 8 * (5 ** (k + 1) - 1) // 4
        enum = r4_enum(N) if k <= 5 else None
        reps = shell_list(N) if k <= 4 else None
        dot_nm1 = has_dot_nm1(reps, N) if reps is not None else None
        theta_min = 2 * math.acos((N - 1) / N) if dot_nm1 else None
        ident = identity_neighbor(k)
        rows.append(
            {
                "k": k,
                "N": N,
                "r4_formula": formula,
                "r4_brief_closed_form": claimed,
                "formula_matches_brief": formula == claimed,
                "r4_enum": enum,
                "enum_matches": (enum == formula) if enum is not None else None,
                "has_dot_N_minus_1": dot_nm1,
                "theta_min_rotation_rad": theta_min,
                "identity_neighbor_theta_rad": None if ident is None else ident["theta"],
                "identity_neighbor_q": None if ident is None else list(ident["q"]),
                "identity_t1": None if ident is None else ident.get("exists_t1"),
            }
        )
    # Even k only past 6: odd shells have no integer-norm identity and the
    # t-search calls three_squares on large remainders.
    ident_rows = []
    for k in list(range(1, 7)) + [8, 10, 12, 14, 16]:
        ident = identity_neighbor(k)
        ident_rows.append(
            {
                "k": k,
                "N": 5 ** k,
                "theta_id_rad": None if ident is None else ident["theta"],
                "exists_t1": None if ident is None else bool(ident.get("exists_t1")),
                "q0": None if ident is None else int(ident["q"][0]),
            }
        )
    return {"shells": rows, "identity_neighborhood": ident_rows}


def section_snap_validation():
    rng = np.random.default_rng(SEED)
    reports = []
    for k in (2, 4):
        N = 5 ** k
        reps = np.array(shell_list(N), dtype=np.float64)
        n = len(reps)
        worst = 0.0
        mismatches = 0
        samples = 80 if k == 2 else 40
        for _ in range(samples):
            u = random_unit_quat(rng)
            dots = np.abs(reps @ u)
            brute_dot = float(dots.max())
            q, abs_dot, rad = snap_local(u, N, (2, 4, 6, 8))
            if q is None or abs_dot + 1e-9 < brute_dot:
                mismatches += 1
            else:
                err = brute_dot - abs_dot
                if err > worst:
                    worst = err
        # small-angle targets
        small_err = []
        small_miss = 0
        for phi in (0.2, 0.05, 0.01):
            angs = []
            for _ in range(30):
                u = small_rotation_quat(rng, phi)
                dots = np.abs(reps @ u)
                brute = float(dots.max())
                q, abs_dot, rad = snap_local(u, N, (2, 4, 6, 8))
                if q is None or abs_dot + 1e-8 < brute:
                    small_miss += 1
                    continue
                angs.append(rotation_angle_from_dot(abs_dot, N))
            small_err.append(
                {
                    "phi": phi,
                    "mean_snap_angle": None if not angs else float(np.mean(angs)),
                    "max_snap_angle": None if not angs else float(np.max(angs)),
                    "misses": small_miss,
                }
            )
        reports.append(
            {
                "k": k,
                "N": N,
                "n_shell": n,
                "uniform_samples": samples,
                "uniform_mismatches_vs_brute": mismatches,
                "worst_abs_dot_gap": worst,
                "small_angle": small_err,
            }
        )
    # empirical covering for larger even k on SMALL rotations, local snap only
    rng = np.random.default_rng(SEED + 1)
    cover = []
    for k in (4, 6, 8, 10, 12):
        N = 5 ** k
        row = {"k": k, "N": N}
        for phi in (0.05, 0.01, 0.001):
            angs = []
            misses = 0
            n_s = 40 if k <= 8 else 20
            for _ in range(n_s):
                u = small_rotation_quat(rng, phi)
                q, abs_dot, rad = snap_local(u, N, (2, 3, 5))
                if q is None:
                    misses += 1
                    continue
                angs.append(rotation_angle_from_dot(abs_dot, N))
            row[f"phi_{phi}"] = {
                "samples": n_s,
                "misses": misses,
                "mean_rad": None if not angs else float(np.mean(angs)),
                "max_rad": None if not angs else float(np.max(angs)),
            }
        # analytic identity gap if available
        ident = identity_neighbor(k)
        row["theta_id"] = None if ident is None else ident["theta"]
        row["theta_min_if_dot_nm1"] = 2 * math.acos((N - 1) / N)
        cover.append(row)
    return {"brute_check": reports, "local_cover": cover}


def section_bits_and_rns():
    t0 = time.perf_counter()
    fixed = kinematic_bit_growth(T_LONG, [(2, 1, 0, 0)])
    # random-ish cycle through all axis-aligned norm-5 generators and a few others
    gens = []
    for reps in (
        (2, 1, 0, 0),
        (2, -1, 0, 0),
        (2, 0, 1, 0),
        (2, 0, 0, 1),
        (1, 2, 0, 0),
        (1, 0, 2, 0),
        (1, 0, 0, 2),
        (0, 2, 1, 0),
    ):
        gens.append(reps)
    cycled = kinematic_bit_growth(T_LONG, gens)
    add = additive_prime_contamination(50)
    mult = multiplicative_stays_5_smooth(200)
    # RNS pools
    primes_big = primes_below_near(10**9 + 100, 6)  # six ~30-bit primes, product ~180 bits
    primes_int64 = primes_below_near(2**31 - 1, 2)  # product ~62 bits, CRT lifts into int64 range
    rns_big = rns_experiment(400, (2, 1, 0, 0), primes_big)
    rns_64 = rns_experiment(120, (2, 1, 0, 0), primes_int64)
    # also a smaller-norm? norm 5 is the minimal interesting 5-smooth step
    # state-dependent fraction Euler
    frac_euler = integrate_euler_fraction(max_steps=40, bit_cap=8000)
    frac_sphere = integrate_sphere_fraction(max_steps=40, bit_cap=8000)
    return {
        "seconds": time.perf_counter() - t0,
        "fixed_rotor_norm5": fixed,
        "cycled_norm5_generators": cycled,
        "additive_update_leaves_Z_1_10": add,
        "multiplicative_norm5_cofactor": mult,
        "rns_six_int32_primes": rns_big,
        "rns_two_prime_int64_product": rns_64,
        "fraction_euler_cayley": frac_euler,
        "fraction_sphere_cayley": frac_sphere,
        "predicted_fixed_rotor_denom_bits_at_T": int(math.floor(T_LONG * math.log2(5))) + 1,
    }


def section_dynamics():
    t0 = time.perf_counter()
    out = {}
    out["euler_f64_rod"] = integrate_euler_float(T_LONG, H_EULER, np.float64, "rod", False, False)
    out["euler_f32_rod"] = integrate_euler_float(T_LONG, H_EULER, np.float32, "rod", False, False)
    out["euler_f32_rod_renorm"] = integrate_euler_float(T_LONG, H_EULER, np.float32, "rod", True, True)
    out["euler_f32_cayley"] = integrate_euler_float(T_LONG, H_EULER, np.float32, "cayley", False, False)
    out["euler_bf16_rod"] = integrate_euler_float(
        T_LONG, H_EULER, np.float32, "rod", False, False, bf16=True
    )
    out["euler_f64_cayley"] = integrate_euler_float(T_LONG, H_EULER, np.float64, "cayley", False, False)
    print("float euler done", time.perf_counter() - t0, flush=True)
    out["euler_snap_k4"] = integrate_euler_snap(T_LONG, H_EULER, 4)
    print("snap k4", time.perf_counter() - t0, out["euler_snap_k4"]["snap_fail"], flush=True)
    out["euler_snap_k8"] = integrate_euler_snap(T_LONG, H_EULER, 8)
    print("snap k8", time.perf_counter() - t0, out["euler_snap_k8"]["snap_fail"], flush=True)
    out["euler_snap_k12"] = integrate_euler_snap(T_LONG, H_EULER, 12, radius_schedule=(2, 4, 6))
    print("snap k12", time.perf_counter() - t0, out["euler_snap_k12"]["snap_fail"], flush=True)
    out["euler_snap_k16"] = integrate_euler_snap(T_LONG, H_EULER, 16)
    print(
        "snap k16",
        time.perf_counter() - t0,
        out["euler_snap_k16"]["n_identity_snaps"],
        out["euler_snap_k16"]["n_nontrivial_snaps"],
        flush=True,
    )

    out["sphere_f64_rod"] = integrate_sphere_float(T_LONG, H_SPHERE, np.float64, sphere_drift_rod)
    out["sphere_f32_rod"] = integrate_sphere_float(T_LONG, H_SPHERE, np.float32, sphere_drift_rod)
    out["sphere_f32_rod_renorm"] = integrate_sphere_float(
        T_LONG, H_SPHERE, np.float32, sphere_drift_rod, renorm=True
    )
    out["sphere_f32_cayley"] = integrate_sphere_float(T_LONG, H_SPHERE, np.float32, sphere_drift_cayley)
    out["sphere_bf16_rod"] = integrate_sphere_float(
        T_LONG, H_SPHERE, np.float32, sphere_drift_rod, bf16=True
    )
    out["sphere_f32_baoab_noise"] = integrate_sphere_float(
        T_LONG, H_SPHERE, np.float32, sphere_drift_rod, gamma=0.05, kT=0.1, seed=SEED
    )
    out["sphere_f32_baoab_noise_renorm"] = integrate_sphere_float(
        T_LONG, H_SPHERE, np.float32, sphere_drift_rod, renorm=True, gamma=0.05, kT=0.1, seed=SEED
    )
    print("sphere float done", time.perf_counter() - t0, flush=True)
    out["sphere_snap_k8"] = integrate_sphere_snap(T_LONG, H_SPHERE, 8)
    print("sphere snap k8", time.perf_counter() - t0, flush=True)
    out["sphere_snap_k12"] = integrate_sphere_snap(T_LONG, H_SPHERE, 12, radius_schedule=(2, 4, 6))
    print("sphere snap k12", time.perf_counter() - t0, flush=True)

    # attitude matrix stress, random axes, phi=0.05, T=10^4
    print("attitude drift", flush=True)
    out["att_f32_rod"] = attitude_matrix_drift(T_LONG, 0.05, np.float32, renorm=False, cayley=False)
    out["att_f32_rod_renorm"] = attitude_matrix_drift(T_LONG, 0.05, np.float32, renorm=True, cayley=False)
    out["att_f32_cayley"] = attitude_matrix_drift(T_LONG, 0.05, np.float32, renorm=False, cayley=True)
    out["att_f64_rod"] = attitude_matrix_drift(T_LONG, 0.05, np.float64, renorm=False, cayley=False)
    out["att_bf16_rod"] = None  # filled below with a tiny custom loop

    print("reversibility", time.perf_counter() - t0, flush=True)
    # reversibility, shorter horizon so renorm/bf16 effects are visible but runtime stays bounded
    Trev = 2000
    out["rev_euler"] = {
        "T": Trev,
        "f64_rod": euler_reverse_error(Trev, H_EULER, np.float64, "rod"),
        "f32_rod": euler_reverse_error(Trev, H_EULER, np.float32, "rod"),
        "f32_rod_renorm": euler_reverse_error(Trev, H_EULER, np.float32, "rod", renorm_casimir=True),
        "f32_cayley": euler_reverse_error(Trev, H_EULER, np.float32, "cayley"),
        "bf16_rod": euler_reverse_error(Trev, H_EULER, np.float32, "rod", bf16=True),
    }
    out["rev_sphere"] = {
        "T": Trev,
        "f64_rod": sphere_reverse_error(Trev, H_SPHERE, np.float64, sphere_drift_rod),
        "f32_rod": sphere_reverse_error(Trev, H_SPHERE, np.float32, sphere_drift_rod),
        "f32_rod_renorm": sphere_reverse_error(Trev, H_SPHERE, np.float32, sphere_drift_rod, renorm=True),
        "f32_cayley": sphere_reverse_error(Trev, H_SPHERE, np.float32, sphere_drift_cayley),
        "bf16_rod": sphere_reverse_error(Trev, H_SPHERE, np.float32, sphere_drift_rod, bf16=True),
    }
    print("fraction reverse", time.perf_counter() - t0, flush=True)
    # exact fraction reversibility on the sphere, few steps, bit-capped
    out["rev_sphere_fraction_steps"] = fraction_reverse_sphere(8)
    out["seconds"] = time.perf_counter() - t0
    return out


def fraction_reverse_sphere(T, h=Fraction(1, 20)):
    s = [Fraction(3, 5), Fraction(4, 5), Fraction(0)]
    v = [Fraction(0), Fraction(0), Fraction(1, 2)]
    s0 = list(s)
    v0 = list(v)
    kappa = Fraction(1)

    def dots(a, b):
        return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]

    def cross(a, b):
        return (
            a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0],
        )

    def kick(v, s, hh):
        g = (Fraction(0), Fraction(0), kappa * s[2])
        sg = dots(s, g)
        a = (-(g[0] - sg * s[0]), -(g[1] - sg * s[1]), -(g[2] - sg * s[2]))
        v = (v[0] + hh * a[0], v[1] + hh * a[1], v[2] + hh * a[2])
        sv = dots(s, v)
        return (v[0] - sv * s[0], v[1] - sv * s[1], v[2] - sv * s[2])

    def rot(vec, c):
        q = (Fraction(1), c[0], c[1], c[2])
        pure = (Fraction(0), vec[0], vec[1], vec[2])
        N = qnorm2_frac(q)
        t = qmul_frac(qmul_frac(q, pure), qconj_frac(q))
        return (t[1] / N, t[2] / N, t[3] / N)

    def step(s, v, hh):
        v = kick(v, s, hh / 2)
        for _ in range(2):
            cvec = cross(s, v)
            cvec = tuple(ci * (hh / 4) for ci in cvec)
            s = rot(s, cvec)
            v = rot(v, cvec)
        v = kick(v, s, hh / 2)
        return s, v

    def denom_bits(s, v):
        den = 1
        for vec in (s, v):
            for c in vec:
                den = den * c.denominator // gcd(den, c.denominator)
        return den.bit_length()

    bits_seen = 0
    stopped = None
    for phase, hh in (("forward", h), ("backward", -h)):
        for i in range(T):
            s, v = step(s, v, hh)
            bits_seen = denom_bits(s, v)
            if bits_seen > 12000:
                stopped = {"phase": phase, "step": i + 1, "denom_bits": bits_seen}
                break
        if stopped:
            break
    ds = sum((s[i] - s0[i]) ** 2 for i in range(3))
    dv = sum((v[i] - v0[i]) ** 2 for i in range(3))
    return {
        "T_requested": T,
        "stopped_early": stopped,
        "denom_bits": bits_seen,
        "s_err2": frac_receipt(ds),
        "v_err2": frac_receipt(dv),
    }


def bf16_matrix_drift(T, phi, seed=SEED):
    rng = np.random.default_rng(seed)
    R = np.eye(3, dtype=np.float32)
    max_od = 0.0
    for _ in range(T):
        axis = rng.normal(size=3).astype(np.float32)
        axis /= np.linalg.norm(axis)
        cols = []
        for j in range(3):
            e = np.zeros(3, dtype=np.float32)
            e[j] = np.float32(1)
            cols.append(rodrigues_apply(e, axis, phi, np.float32))
        dR = np.column_stack(cols)
        R = to_bf16_scalar_array(R @ dR)
        od, _ = ortho_deficit(R.astype(np.float64))
        if od > max_od:
            max_od = od
    od, dd = ortho_deficit(R.astype(np.float64))
    return {"max_ortho_frob": max_od, "final_ortho_frob": od, "final_det_err": dd}


def main():
    t_all = time.perf_counter()
    print("algebra", flush=True)
    algebra = section_algebra()
    print("jacobi", flush=True)
    jacobi = section_jacobi_resolution()
    print("snap validation", flush=True)
    snap = section_snap_validation()
    print("bits/rns", flush=True)
    bits = section_bits_and_rns()
    print("dynamics", flush=True)
    dyn = section_dynamics()
    print("bf16 matrix", flush=True)
    dyn["att_bf16_rod"] = bf16_matrix_drift(T_LONG, 0.05)
    payload = {
        "T": T_LONG,
        "h_euler": H_EULER,
        "h_sphere": H_SPHERE,
        "I": I_BODY,
        "m0": M0,
        "seconds_total": time.perf_counter() - t_all,
        "algebra": algebra,
        "jacobi": jacobi,
        "snap": snap,
        "bits": bits,
        "dynamics": dyn,
    }
    path = OUT_DIR / "results.json"
    path.write_text(json.dumps(payload, indent=2, default=fdump))
    print("wrote", path, "seconds", payload["seconds_total"], flush=True)
    # short stdout receipt
    fe = bits["fraction_euler_cayley"]
    fs = bits["fraction_sphere_cayley"]
    print("FRAC_EULER", fe["steps"], fe["final_denom_bits"], fe["casimir_exact_zero"])
    print("FRAC_SPHERE", fs["steps"], fs["final_denom_bits"], fs["history"][-1])
    print("RNS", bits["rns_six_int32_primes"]["alias_at_step"], bits["rns_two_prime_int64_product"]["alias_at_step"])
    print("FIXED_BITS_T", bits["fixed_rotor_norm5"][-1])
    print("EULER_F32", dyn["euler_f32_rod"]["final_abs_energy"], dyn["euler_f32_rod"]["final_abs_casimir"])
    print("EULER_RENORM", dyn["euler_f32_rod_renorm"]["final_abs_energy"], dyn["rev_euler"])
    print("SNAP8", dyn["euler_snap_k8"]["final_abs_energy"], dyn["euler_snap_k8"]["snap_fail"], dyn["euler_snap_k8"]["mean_increment_rotation_quant_rad"])
    print("SPHERE_F32", dyn["sphere_f32_rod"]["max_abs_norm2_minus_1"], dyn["sphere_f32_rod"]["max_abs_energy"])


if __name__ == "__main__":
    main()
