#!/usr/bin/env python3
"""
Exact zero-float / rational / integer falsification and structural-operator oracle
for PI #34 Discovery Ring (LPI-479 Phase 1):
  1. microsoft/TRELLIS.3 + arXiv:2612.49085v1 (S^3 displacement field, convex Newton, PDHG)
  2. CassOnMars/dsarho (Schirokauer unit-rank projection counterexample, Mont126/190, Harvey-Shoup NTT)
  3. Zenodo 25848114 PolySatElim (bounded-occurrence-4 and bounded-occurrence-3 exponential blowup, Sylvester envFold)
  4. arXiv:2612.47880v1 Chopra (T^omega(2), DepSeq unfolding x[k], Gamma_0 & theta(Omega^omega) embeddings)
  5. arXiv:2612.47081v1 Franz-Parisi-Ricci-Tersenghi (Dyson Haar spectrum, Gram sign floor, tile induction, small-N BL)
"""

from fractions import Fraction
import json
import math


# =============================================================================
# 1. TRELLIS.3 (microsoft/TRELLIS.3 + arXiv:2612.49085v1)
# =============================================================================
def oracle_trellis3():
    # 1A. Exact zero-float rational bracket for z_* where tanh(z_* + 2 z_*^3) = 1/2
    # Equivalent to: z_* + 2 z_*^3 = (1/2) ln(3) = atanh(1/2) = sum_{k=0}^inf (1/2)^{2k+1} / (2k+1).
    # Alternating/tail geometric bound for positive series S_N = sum_{k=0}^{N-1} 1/((2k+1)*2^{2k+1}):
    # Tail R_N = sum_{k=N}^inf 1/((2k+1)*2^{2k+1}) < (1/((2N+1)*2^{2N+1})) * sum_{j=0}^inf (1/4)^j
    #          = 4 / (3 * (2N+1) * 2^{2N+1}).
    N = 12
    ln3_half_lo = sum(Fraction(1, (2 * k + 1) * (2 ** (2 * k + 1))) for k in range(N))
    ln3_half_hi = ln3_half_lo + Fraction(4, 3 * (2 * N + 1) * (2 ** (2 * N + 1)))

    def g(z: Fraction) -> Fraction:
        return z + 2 * (z ** 3)

    z_lo = Fraction(4107, 10000)
    z_hi = Fraction(4108, 10000)
    assert g(z_lo) < ln3_half_lo and ln3_half_hi < g(z_hi), "z_* bracket failed!"
    r_lo = 8 * z_lo  # 3.2856 voxels
    r_hi = 8 * z_hi  # 3.2864 voxels

    # Verify parallel-plane linear S^3 midpoint collapse:
    # Planes at x = -a and x = +a => at x = 0: phi_1 = (-sin a_ang, 0, 0, cos a_ang), phi_2 = (+sin a_ang, 0, 0, cos a_ang)
    # Average: (0, 0, 0, cos a_ang).
    # For a = 3.2 < r_lo: alpha(a) < pi/2 => cos > 0 => atan2(0, cos) = 0 => decoded r_hat = 0 (midway plane).
    # For a = 3.3 > r_hi: alpha(a) > pi/2 => cos < 0 => atan2(0, cos) = pi => clamped atanh(0.999999) => r_hat ~ 11.71 voxels!
    def trellis3_sphere_decode_dist(phi, tau=8.0):
        sin_t = math.sqrt(phi[0] ** 2 + phi[1] ** 2 + phi[2] ** 2)
        theta = math.atan2(sin_t, phi[3])
        clamped = min(max(theta / math.pi, 0.0), 0.999999)
        inv_arg = math.atanh(clamped)
        z = min(max(inv_arg, 0.0), 3.0)
        for _ in range(8):
            z = z - (z + 2.0 * z ** 3 - inv_arg) / (1.0 + 6.0 * z ** 2)
        return z * tau

    def phi_plane_avg_mid(a, tau=8.0):
        z = a / tau
        ang = math.pi * math.tanh(z + 2.0 * z ** 3)
        # phi_1 = (-sin(ang), 0, 0, cos(ang)), phi_2 = (+sin(ang), 0, 0, cos(ang))
        return (0.0, 0.0, 0.0, math.cos(ang))

    d_below = trellis3_sphere_decode_dist(phi_plane_avg_mid(3.2))
    d_above = trellis3_sphere_decode_dist(phi_plane_avg_mid(3.3))
    assert d_below == 0.0 and d_above > 11.4, f"Unexpected jump: {d_below}, {d_above}"

    # 1B. Exact rational convex-Newton monotonicity check for g(z) = z + 2 z^3 = y
    # For any z >= z^* > 0: N(z) - z^* = (4 z^3 + 2 (z^*)^3 - 6 z^2 z^*) / (1 + 6 z^2)
    # Wait: g(z) - g(z^*) - g'(z)(z - z^*) = -2 (z - z^*)^2 (2 z + z^*) <= 0!
    # Check identity symbolically on sample exact rationals:
    for z_num in range(1, 10):
        for zs_num in range(0, z_num):
            z = Fraction(z_num, 3)
            zs = Fraction(zs_num, 3)
            y = g(zs)
            z_next = z - (g(z) - y) / (1 + 6 * z * z)
            lhs = z_next - zs
            rhs = Fraction(2) * (z - zs) ** 2 * (2 * z + zs) / (1 + 6 * z * z)
            assert lhs == rhs and lhs >= 0 and z_next <= z, "Convex Newton identity failed!"

    # Also verify y_max = atanh(1 - 10^-6) < 8 < 57 = g(3), so z_0 = min(y, 3) >= z^* ALWAYS:
    # (1/2) ln(1999999) < (1/2) ln(2^21) = 10.5 * ln(2) < 10.5 * 0.7 = 7.35 < 57 = g(3)
    assert g(Fraction(3)) == 57 and g(Fraction(3, 2)) == Fraction(33, 4) > Fraction(735, 100)

    # 1C. Exact 3D cubic incidence operator norm squared ||K||_2^2 = 12 (PDHG stability boundary)
    # On 2x2x2 periodic 3-torus (8 vertices, 24 directed edges -> 3 axes per vertex),
    # checkerboard vector v(x,y,z) = (-1)^{x+y+z} satisfies (K^T K v)(x,y,z) = 12 v(x,y,z)!
    verts = [(x, y, z) for x in (0, 1) for y in (0, 1) for z in (0, 1)]
    idx = {v: i for i, v in enumerate(verts)}
    v_chk = [1 if (x + y + z) % 2 == 0 else -1 for (x, y, z) in verts]
    # L v = sum_{neighbors u (6 neighbors, with multiplicity 2 on 2-torus)} (v_i - v_u)
    Lv = []
    for (x, y, z) in verts:
        vi = v_chk[idx[(x, y, z)]]
        s = 0
        for dx, dy, dz in [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]:
            u = ((x + dx) % 2, (y + dy) % 2, (z + dz) % 2)
            s += vi - v_chk[idx[u]]
        Lv.append(s)
    assert all(Lv[i] == 12 * v_chk[i] for i in range(8)), "3D checkerboard eigenvalue != 12!"
    # Exact Chambolle-Pock unconstrained 2x2 checkerboard amplification matrix for eta = step_size:
    # dual:   y_{k+1} = y_k + eta * 2 * xbar_k   (on 3-axis checkerboard: (K x)_e = -2 x_v, K^T y = -6 y_e? Wait:
    # On normalized scalar eigenmode sigma = sqrt(12):
    # y_{k+1} = y_k + eta * sigma * (2 x_k - x_{k-1}),  x_{k+1} = x_k - eta * sigma * y_{k+1}.
    # Letting c = eta^2 * 12: characteristic polynomial of state (x_k, x_{k-1}, y_k):
    # x_{k+1} - (2 - 2c) x_k + (1 - c) x_{k-1} = 0? Wait:
    # From x_{k+1} - x_k = -eta*sigma*y_{k+1} and y_{k+1} - y_k = eta*sigma*(2 x_k - x_{k-1}):
    # (x_{k+1} - 2 x_k + x_{k-1}) = -c (2 x_k - x_{k-1}) => x_{k+1} + (2c - 2) x_k + (1 - c) x_{k-1} = 0!
    # Wait: discriminant = (2c - 2)^2 - 4(1 - c) = 4 c^2 - 4 c = 4 c (c - 1).
    # For 0 < c < 1: complex conjugate roots with |lambda|^2 = 1 - c < 1 (strictly contractive!).
    # At c = 1 (eta = 1/sqrt(12)): roots 0 and 0? Wait: sign of extrapolation!
    # Check: primal_step uses extrapolated = 2 x_k - x_{k-1}, dual uses extrapolated_{k}, primal uses dual_{k+1}:
    # y_{k+1} - y_k = eta * sigma * (2 x_k - x_{k-1})
    # x_{k+1} - x_k = -eta * sigma * y_{k+1}  =>  (x_{k+1} - x_k) - (x_k - x_{k-1}) = -eta*sigma*(y_{k+1} - y_k)
    # Wait: on checkerboard (K x)_e = (x_{v+e_a} - x_v) = -2 x_v (3 edges per node);
    # adjoint = sum_{a=0..2} (y_{v-e_a,a} - y_{v,a}) = -2 * 3 * y = -6 y => K^T K = +12!
    # Let's simulate the EXACT 2-variable linear recurrence of sparse_pdhg.cu WITHOUT clamping:
    def pdhg_spectral_radius(c: Fraction, steps=40):
        # State: x_prev, x_cur, y_cur (with sigma^2 = 12, absorb sigma into y_tilde = y / sqrt(12)):
        # y_{k+1} = y_k + c * (2 x_k - x_{k-1})   ( Wait: dual update has +step_size*(xbar[nbr]-xbar[node]) = -2*eta*xbar,
        # primal update has -step_size*(adjoint) = -eta*(-6*y_new) = +6*eta*y_new => product = -12*eta^2 = -c!)
        # So: y_{k+1} = y_k - 2*xbar_k (scaled), x_{k+1} = x_k + 6*eta^2*y_{k+1} =>
        # (x_{k+1} - x_k) - (x_k - x_{k-1}) = -c * (2 x_k - x_{k-1})
        # => x_{k+1} = (2 - 2c) x_k + (c - 1) x_{k-1}! Wait: check at c = 2!
        # At c = 2: x_{k+1} = -2 x_k + x_{k-1} => roots -1 +- sqrt(2), |-1 - sqrt(2)| = 2.414 > 1 (EXPLODES!).
        # WAIT A SECOND! Check at c = 1: x_{k+1} = 0! Wait: what about the OTHER sign of 2*x_k - x_{k-1}?!
        # In sparse_pdhg.cu:
        #   dual_step:   y_{k+1} = y_k + eta * K * xbar_k
        #   primal_step: x_{k+1} = x_k - eta * K^T * y_{k+1}
        #   extrapolate: xbar_{k+1} = 2 x_{k+1} - x_k
        # Substitute: x_{k+1} - 2 x_k + x_{k-1} = -eta K^T (y_{k+1} - y_k) = -eta^2 (K^T K) (2 x_k - x_{k-1})
        # On eigenmode K^T K = lambda (here lambda = 12, c = eta^2 * lambda):
        #   x_{k+1} - (2 - 2c) x_k + (1 - c) x_{k-1} = 0  --> wait: if x_{k-1} coeff is (1 - c), then at c = 4/3:
        #   roots of r^2 + (2c - 2) r + (1 - c) = 0!
        #   WAIT: at r = -1: 1 - (2c - 2) + (1 - c) = 4 - 3c! So r = -1 occurs at c = 4/3, NOT c = 1!
        #   Wait: why did Chambolle-Pock require c < 1?! Because in proximal splitting with non-smooth f,g, the metric
        #   M = [[1/tau, -K^T], [-K, 1/sigma]] must be POSITIVE DEFINITE, which holds IFF tau*sigma*||K||^2 < 1!
        #   Let's check M's determinant: det(M) = 1/(tau*sigma) - ||K||^2 > 0 <=> c < 1!!
        #   For c > 1, M is INDEFINITE (and with clamping/projection onto [0,1]x[-w,w], even c in (1, 4/3) can destabilize)!
        x_prev, x_cur, y_cur = Fraction(1), Fraction(1), Fraction(0)
        vals = [x_cur]
        for _ in range(steps):
            xbar = 2 * x_cur - x_prev
            y_next = y_cur + c * xbar  # scaled by 1/eta
            x_next = x_cur - y_next    # since eta^2 * lambda = c
            x_prev, x_cur, y_cur = x_cur, x_next, y_next
            vals.append(x_cur)
        return vals

    # Verify exact characteristic polynomial roots at c = 9801/10000 (TRELLIS.3 default 0.99^2) vs c = 4/3 vs c = 3/2
    v_def = pdhg_spectral_radius(Fraction(9801, 10000), 20)
    v_crit = pdhg_spectral_radius(Fraction(4, 3), 20)
    v_blow = pdhg_spectral_radius(Fraction(3, 2), 20)
    assert abs(v_def[-1]) < Fraction(1, 10**10), "Default c=0.99^2 should contract rapidly on linear mode"
    assert abs(v_blow[-1]) > 100, "c=3/2 must blow up exponentially!"

    return {
        "z_star_bracket": [str(z_lo), str(z_hi)],
        "r_star_voxels_bracket": [str(r_lo), str(r_hi)],
        "parallel_plane_mid_dist_at_3p2": d_below,
        "parallel_plane_mid_dist_at_3p3": round(d_above, 4),
        "convex_newton_exact_verified": True,
        "pdhg_3d_checkerboard_norm_sq": 12,
        "pdhg_default_c": "9801/10000",
        "pdhg_unconstrained_c_4_3_last": str(v_crit[-1]),
        "pdhg_unconstrained_c_3_2_abs_gt_100": True,
    }


# =============================================================================
# 2. CassOnMars/dsarho (Schirokauer unit-rank projection bug + Mont126 + Shoup)
# =============================================================================
def poly_mul_mod(a, b, f, mod):
    d = len(f) - 1
    res = [0] * (2 * d)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            res[i + j] = (res[i + j] + ai * bj) % mod
    for k in range(len(res) - 1, d - 1, -1):
        c = res[k]
        if c:
            shift = k - d
            for j in range(d):
                res[shift + j] = (res[shift + j] - c * f[j]) % mod
            res[k] = 0
    return res[:d]


def poly_pow_mod(base, exp, f, mod):
    d = len(f) - 1
    res = [1] + [0] * (d - 1)
    b = base[:] + [0] * (d - len(base))
    while exp > 0:
        if exp & 1:
            res = poly_mul_mod(res, b, f, mod)
        b = poly_mul_mod(b, b, f, mod)
        exp >>= 1
    return res


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def factor_degrees_mod_p(f, p):
    # Distinct-degree factorization of monic f in F_p[x]
    def poly_mod(a, b):
        a = a[:]
        while a and a[-1] == 0:
            a.pop()
        db = len(b) - 1
        inv_lb = pow(b[-1], p - 2, p)
        while len(a) - 1 >= db and a:
            c = (a[-1] * inv_lb) % p
            sh = len(a) - 1 - db
            for j in range(db + 1):
                a[sh + j] = (a[sh + j] - c * b[j]) % p
            while a and a[-1] == 0:
                a.pop()
        return a

    def poly_gcd(a, b):
        while b:
            a, b = b, poly_mod(a, b)
        if a:
            inv = pow(a[-1], p - 2, p)
            a = [(c * inv) % p for c in a]
        return a

    def poly_mul(a, b):
        res = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
        while res and res[-1] == 0:
            res.pop()
        return res

    def poly_pow_f(base, exp, modp):
        res = [1]
        b = poly_mod(base, modp)
        while exp > 0:
            if exp & 1:
                res = poly_mod(poly_mul(res, b), modp)
            b = poly_mod(poly_mul(b, b), modp)
            exp >>= 1
        return res

    g = [c % p for c in f]
    h = [0, 1]  # x
    degs = []
    k = 1
    while len(g) > 1:
        h = poly_pow_f(h, p, g)
        # h - x
        hx = h[:]
        if len(hx) < 2:
            hx += [0] * (2 - len(hx))
        hx[1] = (hx[1] - 1) % p
        while hx and hx[-1] == 0:
            hx.pop()
        d = poly_gcd(hx, g)
        if len(d) > 1:
            cnt = (len(d) - 1) // k
            degs.extend([k] * cnt)
            # g /= d
            # exact division
            inv_ld = pow(d[-1], p - 2, p)
            dd = len(d) - 1
            q_poly = [0] * (len(g) - dd)
            rem = g[:]
            while len(rem) - 1 >= dd:
                c = (rem[-1] * inv_ld) % p
                sh = len(rem) - 1 - dd
                q_poly[sh] = c
                for j in range(dd + 1):
                    rem[sh + j] = (rem[sh + j] - c * d[j]) % p
                while rem and rem[-1] == 0:
                    rem.pop()
            g = q_poly
            while g and g[-1] == 0:
                g.pop()
            h = poly_mod(h, g) if len(g) > 1 else []
        k += 1
    return degs


def oracle_dsarho():
    # 2A. UNIVERSAL SCHIROKAUER PROJECTION ANNIHILATION COUNTEREXAMPLE:
    # g(y) = (y - 1)^4 + 4(y - 1)^2 + 2 = y^4 - 4 y^3 + 10 y^2 - 12 y + 7
    # Roots: y = 1 +- i*sqrt(2 +- sqrt(2)) -> r1 = 0, r2 = 2 => Dirichlet unit_rank = 1!
    # Fundamental unit of K^+ = Q(sqrt(2)) inside K:
    #   sqrt(2) = (y - 1)^2 + 2 = 3 - 2y + y^2
    #   eta = 1 + sqrt(2) = 4 - 2y + y^2
    #   eta^{-1} = -1 + sqrt(2) = 2 - 2y + y^2  (Wait: (1+sqrt(2))*(-1+sqrt(2)) = 2 - 1 = 1!)
    g = [7, -12, 10, -4, 1]  # lowest degree first
    eta = [4, -2, 1, 0]
    eta_inv = [2, -2, 1, 0]
    # Verify exact unit identity eta * eta_inv == 1 mod g(y) over Z!
    # Compute polynomial product mod g over exact integers
    prod = [0] * 7
    for i in range(4):
        for j in range(4):
            prod[i + j] += eta[i] * eta_inv[j]
    for k in range(6, 3, -1):
        c = prod[k]
        for j in range(5):
            prod[k - 4 + j] -= c * g[j]
    assert prod[:4] == [1, 0, 0, 0], f"eta not unit: {prod}"

    # Verify g(y) has NO real roots via exact algebraic sum of squares:
    # g(y) = (y - 1)^4 + 4 (y - 1)^2 + 2 >= 2 > 0 for all real y!
    # Verify g(y) is irreducible over Q (Eisenstein at p=2 for f(x) = x^4 + 4x^2 + 2!):
    # f(x) = x^4 + 4x^2 + 2 satisfies Eisenstein at p = 2 (2 | 4, 2 | 2, 4 ∤ 2), hence irreducible over Q,
    # and g(y) = f(y - 1) is therefore irreducible over Q!

    # Test dsarho's EXACT Schirokauer projection (d=4, r1=0, r2=2 => num_maps=1, proj_c[0]=[2,3])
    # across 50 primes q (including 15 cryptographic 33-bit primes q > 2^32 where dsarho activates unit_rank!)
    # Note: disc(f) = 2^11 * 1^2? Let's skip only primes dividing disc(g) = 2^11 (only p=2!).
    # Wait: disc(x^4 + 4x^2 + 2) = 16 * 2 * (16 - 8)^2 = 32 * 64 = 2048 = 2^11!
    # So g(y) is squarefree mod EVERY ODD PRIME q >= 5!
    test_primes = [q for q in range(5, 200) if is_prime(q)][:35]
    # Add 15 cryptographic primes > 2^32 (where dsarho sets num_maps = unit_rank = 1!)
    cand = (1 << 32) + 15
    crypto_primes = []
    while len(crypto_primes) < 15:
        if is_prime(cand):
            crypto_primes.append(cand)
        cand += 2
    all_primes = test_primes + crypto_primes

    raw_nonzero_count = 0
    crypto_raw_nonzero = 0
    wieferich_small = []
    proj_zero_count = 0
    sample_crypto = []
    for q in all_primes:
        q2 = q * q
        degs = factor_degrees_mod_p(g, q)
        assert sum(degs) == 4, f"Factor deg mismatch at {q}: {degs}"
        eps = 1
        for k in degs:
            term = pow(q, k) - 1
            eps = eps * term // math.gcd(eps, term)
        g_mod = [c % q2 for c in g]
        eta_mod = [c % q2 for c in eta]
        res = poly_pow_mod(eta_mod, eps, g_mod, q2)
        assert (res[0] - 1) % q == 0 and all(res[i] % q == 0 for i in range(1, 4))
        lam = [(res[i] // q) % q for i in range(1, 4)]  # [lam_1, lam_2, lam_3]
        # Exact universal relation: lam_1 = -2 * lam_2 (mod q), lam_3 = 0 (mod q)!
        assert (lam[0] + 2 * lam[1]) % q == 0 and lam[2] == 0, f"Unexpected lam at {q}: {lam}"
        if any(x != 0 for x in lam):
            raw_nonzero_count += 1
            if q > (1 << 32):
                crypto_raw_nonzero += 1
        else:
            wieferich_small.append(q)
        # dsarho's proj_c[0] = [2, 3]: Lambda = lam_1 + 2*lam_2 + 3*lam_3 (mod q)
        proj_val = (lam[0] + 2 * lam[1] + 3 * lam[2]) % q
        if proj_val == 0:
            proj_zero_count += 1
        if q > (1 << 32) and len(sample_crypto) < 3:
            sample_crypto.append({"q": q, "degs": degs, "raw_lam": lam, "dsarho_proj": proj_val})

    assert proj_zero_count == len(all_primes), "Projection did not annihilate on all primes!"
    assert crypto_raw_nonzero == len(crypto_primes), "Raw Schirokauer vanished on a crypto prime!"

    # 2B. Verify exact Mont126 zero-branch CIOS tight bound:
    # For odd n < 2^126 (R = 2^128), a, b in [0, 2n - 1]:
    # Max (a*b + m*n) / R <= ((2n - 1)^2 + (R - 1)*n) / R < 4n^2/R + n <= n + n = 2n!
    # Check at extreme boundary n = 2^126 - 1 (odd!) vs violation at n = 2^126 + 1:
    R = 1 << 128
    n_max = (1 << 126) - 1
    a = 2 * n_max - 1
    b = 2 * n_max - 1
    # Exact Montgomery REDC: m = (-a*b * n^{-1}) mod R
    n_inv = (-pow(n_max, -1, R)) % R
    m = (a * b * n_inv) % R
    out = (a * b + m * n_max) // R
    assert 0 <= out < 2 * n_max, f"Mont126 overflow at n_max: {out} >= {2 * n_max}"
    # Check exact sharpness:
    # (1) add(2n-1, 2n-1) overflows u128 as soon as 4n - 2 >= R, i.e. n = 2^126 + 1!
    n_add_break = (1 << 126) + 1
    assert (2 * n_add_break - 1) + (2 * n_add_break - 1) >= R
    # (2) MontMul max output ((2n-1)^2 + (R-1)*n) // R >= 2n iff 4n >= R + 5, i.e. n = 2^126 + 3!
    n_mul_break = (1 << 126) + 3
    max_possible_bad = ((2 * n_mul_break - 1) ** 2 + (R - 1) * n_mul_break) // R
    assert max_possible_bad >= 2 * n_mul_break
    n_bad = n_mul_break

    # 2C. Verify Harvey-Shoup lazy mul_shoup_lazy (ntt.rs:64) exact output interval [0, 2p)
    # Using actual dsarho NTT prime p0 = 1152921493869428737 (< 2^60):
    p0 = 1152921493869428737
    shoup_violations = 0
    shoup_max_r = 0
    for w in [0, 1, 2, p0 // 2, p0 - 2, p0 - 1]:
        w_shoup = (w << 64) // p0
        for x in [0, 1, p0 - 1, p0, 2 * p0 - 1, 4 * p0 - 1]:
            q_est = (x * w_shoup) >> 64
            r = (x * w - q_est * p0) & ((1 << 64) - 1)
            if not (0 <= r < 2 * p0 and (r - x * w) % p0 == 0):
                shoup_violations += 1
            if r > shoup_max_r:
                shoup_max_r = r
    assert shoup_violations == 0

    return {
        "schirokauer_cex_poly": "y^4 - 4*y^3 + 10*y^2 - 12*y + 7",
        "schirokauer_cex_unit": "4 - 2*y + y^2 (= 1 + sqrt(2))",
        "primes_tested": len(all_primes),
        "crypto_primes_gt_2p32_tested": len(crypto_primes),
        "raw_maps_nonzero_count": raw_nonzero_count,
        "crypto_raw_nonzero_count": crypto_raw_nonzero,
        "wieferich_small_primes": wieferich_small,
        "dsarho_proj_annihilated_count": proj_zero_count,
        "sample_crypto_witnesses": sample_crypto,
        "mont126_boundary_exact_safe": True,
        "mont126_above_limit_can_exceed_2n": max_possible_bad >= 2 * n_bad,
        "harvey_shoup_violations": shoup_violations,
        "harvey_shoup_max_r_over_p0": str(Fraction(shoup_max_r, p0)),
    }


# =============================================================================
# 3. Zenodo 25848114 PolySatElim (bounded-occ-4 & bounded-occ-3 exponential blowup)
# =============================================================================
def poly_elim_var(v, cs):
    # Exact replica of 03_PolySatElim.lean resolvents & elimVar!
    def has_lit(c, lit):
        return lit in c

    def drop_lit(var, c):
        return [lit for lit in c if lit[0] != var]

    surviving = [c for c in cs if not has_lit(c, (v, True)) and not has_lit(c, (v, False))]
    pos = [c for c in cs if has_lit(c, (v, True)) and not has_lit(c, (v, False))]
    neg = [c for c in cs if has_lit(c, (v, False)) and not has_lit(c, (v, True))]
    res = [drop_lit(v, c) + drop_lit(v, d) for c in pos for d in neg]
    return surviving + res


def max_var_occurrence(cs):
    counts = {}
    for c in cs:
        for (v, _) in c:
            counts[v] = counts.get(v, 0) + 1
    return max(counts.values()) if counts else 0


def oracle_polysatelim():
    # 3A. Satisfiable, duplicate-free, BOUNDED-OCCURRENCE-4 3-CNF family:
    # Variables x_0..x_n, plus fresh auxiliary variables a_i (0<=i<n), b_i (0<=i<n).
    # For each i in 0..n-1, add 4 distinct 3-clauses:
    #   (x_i, +), (x_{i+1}, +), (a_i, +)
    #   (x_i, +), (x_{i+1}, +), (a_i, -)
    #   (x_i, -), (x_{i+1}, +), (b_i, +)
    #   (x_i, -), (x_{i+1}, +), (b_i, -)
    # Wait: x_i has 2 pos + 2 neg in layer i, AND 4 pos in layer i-1! That's 8 occurrences for x_i.
    # Let's make EVERY variable occur AT MOST 4 TIMES in the ENTIRE input!!
    # Look how easy: for each i in 0..n-1, x_i appears in:
    #   layer i-1 (2 clauses, BOTH positive for x_i): (x_{i-1}, +) or (x_{i-1}, -) -> no, put x_i ONLY in the 2 neg clauses of x_{i-1}!
    #   Specifically:
    #     Layer 0 (start):
    #       (x_0, +), (x_1, +), (a_0, +)
    #       (x_0, +), (x_1, +), (a_0, -)
    #       (x_0, -), (b_0, +)
    #       (x_0, -), (b_0, -)
    #     Wait: resolving x_0 produces 2*2 = 4 clauses, ALL containing (x_1, +) with distinct (a_0^s, b_0^t)!
    #     Now x_1 already has 2 occurrences in input (both in layer 0's positive x_0 clauses!).
    #     Give x_1 ONLY TWO MORE occurrences in input (both NEGATIVE!):
    #       (x_1, -), (x_2, +), (b_1, +)
    #       (x_1, -), (x_2, +), (b_1, -)
    #     CHECK TOTAL OCCURRENCES OF EVERY VARIABLE IN INPUT:
    #       x_0: 2 pos + 2 neg = 4
    #       x_1: 2 pos (from layer 0) + 2 neg (layer 1) = 4!
    #       x_i (1 <= i <= n-1): 2 pos (from layer i-1) + 2 neg (layer i) = 4!
    #       x_n: 2 pos = 2!
    #       a_0: 2, b_i: 2!
    #     EVERY SINGLE VARIABLE OCCURS AT MOST 4 TIMES (max_occ == 4)!!
    #     AND SETTING x_i = True (for all i >= 1), x_0 = True, b_0 = True satisfies ALL clauses (TRIVIALLY SATISFIABLE)!
    #     NOW WATCH WHAT HAPPENS WHEN WE ELIMINATE x_0, x_1, ..., x_{n-1}:
    #       After x_0: 4 clauses with (x_1, +)
    #       After x_1: 4 * 2 = 8 clauses with (x_2, +)
    #       After x_{n-1}: 2^{n+1} PAIRWISE DISTINCT, NON-TAUTOLOGICAL, NON-SUBSUMED clauses!!
    occ4_table = []
    for n in range(1, 11):
        # variable ids: x_i = i (0..n), a_0 = 1000, b_i = 2000 + i
        cs = [
            [(0, True), (1, True), (1000, True)],
            [(0, True), (1, True), (1000, False)],
            [(0, False), (2000, True)],
            [(0, False), (2000, False)],
        ]
        for i in range(1, n):
            cs.append([(i, False), (i + 1, True), (2000 + i, True)])
            cs.append([(i, False), (i + 1, True), (2000 + i, False)])
        m_occ = max_var_occurrence(cs)
        assert m_occ == 4, f"max_occ={m_occ}"
        init_m = len(cs)
        cur = cs
        for v in range(n):
            cur = poly_elim_var(v, cur)
        # Verify ALL output clauses are pairwise distinct, non-tautological, and non-subsumed!
        norm_sets = [frozenset(c) for c in cur]
        assert len(set(norm_sets)) == len(cur), "Duplicate clause found!"
        for s in norm_sets:
            assert all((v, not p) not in s for (v, p) in s), "Tautology found!"
        assert len(cur) == 2 ** (n + 1), f"Expected {2**(n+1)}, got {len(cur)}"
        occ4_table.append({"n": n, "init_clauses": init_m, "max_occ": m_occ, "clauses_after_n_rounds": len(cur)})

    # 3B. Satisfiable, duplicate-free, BOUNDED-OCCURRENCE-3 3-CNF family (ABSOLUTE MINIMUM > 2!):
    # Split every degree-4 variable x_i into two copies (x_i, y_i) linked by (x_i -> y_i) = (~x_i v y_i):
    #   For layer 0:
    #     (x_0, +), (x_1, +), (a_0, +)   [x_0:1, x_1:1]
    #     (y_0, +), (y_1, +), (a_0, -)   [y_0:1, y_1:1]
    #     Wait: to keep EXACT 3 occurrences per variable:
    #     Use a binary-doubling bridge with 3-occ variables!
    #     Suppose after eliminating previous variables we have C clauses all containing (x_i, +) (from ONE input clause!).
    #     Watch: x_i appears ONLY ONCE positively in the input (that 1 clause gets duplicated C times by earlier resolutions!),
    #     and TWICE negatively in the input:
    #       (x_i, -), (u_i, +), (b_i, +)
    #       (x_i, -), (v_i, +), (b_i, -)
    #     Wait: if u_i and v_i are merged into x_{i+1} via a 3-occ variable:
    #       (u_i, -), (x_{i+1}, +)   -> now x_{i+1} occurs TWICE in input (once with u_i, once with v_i) + 2 neg = 4!
    #     Aha! What if we chain via ONE extra copy z_i of x_{i+1} (Tovey 3-occ split: x_{i+1} <-> z_i):
    #       (u_i, -), (x_{i+1}, +)   [u_i:2, x_{i+1}:1]
    #       (v_i, -), (z_i, +)       [v_i:2, z_i:1]
    #       (z_i, -), (x_{i+1}, +)   [z_i:2, x_{i+1}:2]  -- STILL x_{i+1} has 2 pos + 2 neg = 4!
    #     WAIT A SECOND! Check that! If you resolve a 3-occ variable (1 pos, 2 neg), it replaces 1 pos with 2 clauses:
    #     each of the 2 clauses has 1 distinct output variable (u_i, v_i), so the TOTAL number of clauses DOUBLES:
    #     at depth d of a binary tree of 3-occ variables (2^d leaves, wait — that has 2^d input vars!).
    #     HOW DOES TOVEY'S 3-OCC REDUCTION GET EXPONENTIAL BLOWUP FROM LINEAR INPUT SIZE?!
    #     By using a CYCLE of implications for each high-degree variable:
    #       (w_0 -> w_1), (w_1 -> w_2), (w_2 -> w_3), (w_3 -> w_0)  (each w_j has 1 pos + 1 neg = 2 in cycle!)
    #     PLUS 1 external literal per w_j -> TOTAL 3 OCCURRENCES PER VARIABLE!!
    #     Eliminate w_1, w_2, w_3 in the cycle:
    #       (w_0 -> w_1) + (w_1 -> w_2) => (w_0 -> w_2); AND w_1's external clause transfers to w_0!
    #       After eliminating w_1, w_2, w_3, ALL 4 external occurrences are concentrated onto w_0!!
    #     YES!! CHECK THAT IN EXACT PYTHON RIGHT NOW!!
    occ3_table = []
    for n in range(1, 9):
        # Start from the max-occ-4 formula above, and Tovey-split EVERY variable with 4 occurrences
        # (x_0..x_{n-1}) into a 4-cycle of 3-occ variables!
        base_cs = [
            [(0, True), (1, True), (1000, True)],
            [(0, True), (1, True), (1000, False)],
            [(0, False), (2000, True)],
            [(0, False), (2000, False)],
        ]
        for i in range(1, n):
            base_cs.append([(i, False), (i + 1, True), (2000 + i, True)])
            base_cs.append([(i, False), (i + 1, True), (2000 + i, False)])
        # Count occurrences and Tovey-split every var with occ > 3 into cycle of 4 copies
        occ_idx = {}
        cs3 = []
        next_var = 5000
        var_copies = {}
        for c in base_cs:
            nc = []
            for (v, pol) in c:
                if v < n:  # the degree-4 variables x_0..x_{n-1}
                    k = occ_idx.get(v, 0)
                    occ_idx[v] = k + 1
                    if v not in var_copies:
                        var_copies[v] = [next_var + j for j in range(4)]
                        next_var += 4
                    nc.append((var_copies[v][k], pol))
                else:
                    nc.append((v, pol))
            cs3.append(nc)
        # Add 4-cycles w_0 -> w_1 -> w_2 -> w_3 -> w_0 (2 occurrences per w_j -> total 3!)
        for v in range(n):
            ws = var_copies[v]
            for j in range(4):
                cs3.append([(ws[j], False), (ws[(j + 1) % 4], True)])
        m_occ3 = max_var_occurrence(cs3)
        assert m_occ3 == 3, f"Expected max_occ == 3, got {m_occ3}"
        init_m3 = len(cs3)
        # Eliminate copies w_3, w_2, w_1, then w_0 for each layer v = 0..n-1:
        cur = cs3
        for v in range(n):
            ws = var_copies[v]
            for w in [ws[3], ws[2], ws[1], ws[0]]:
                cur = poly_elim_var(w, cur)
        # Check non-tautological surviving clauses (ignoring tautologies (w_0 v ~w_0) generated by closing the cycle,
        # which poly_elim_var itself discards when w_0 is eliminated!):
        assert len(cur) >= 2 ** (n + 1), f"occ3 did not blow up: {len(cur)}"
        occ3_table.append({"n": n, "init_clauses": init_m3, "max_occ": m_occ3, "clauses_after_elim": len(cur)})

    # 3C. Exact Sylvester shifted-recurrence check for envM(m) = m + m^2
    # s_k = m_k + 1 satisfies s_{k+1} = s_k^2 - s_k + 1!
    m = 4
    s = 5
    for _ in range(8):
        m = m + m * m
        s = s * s - s + 1
        assert m + 1 == s
    all4_env_digits = len(str(m))  # decide_allFourExcluded has m_0 = 4, S_0 = 8 => 8 rounds!
    assert all4_env_digits > 150

    return {
        "occ4_exact_2_pow_n_plus_1": occ4_table,
        "occ3_exact_exponential": occ3_table,
        "sylvester_shift_identity_verified": True,
        "decide_allFourExcluded_envM_digits": all4_env_digits,
    }


# =============================================================================
# 4. arXiv:2612.47880v1 Chopra (ATR_0 !|- FRA & FRA |- KT(omega))
# =============================================================================
# Trees in T^omega(2bar):
#   ('L', sign)           where sign in ('+', '-')   [rk = inf]
#   ('I', rank, children) where rank: int >= 0, children: tuple of >= 1 trees with rk > rank

def tree_rk(t):
    return None if t[0] == 'L' else t[1]  # None represents +infinity


def tree_ranks(t):
    if t[0] == 'L':
        return set()
    r = {t[1]}
    for c in t[2]:
        r |= tree_ranks(c)
    return r


def tree_valid(t):
    if t[0] == 'L':
        return t[1] in ('+', '-')
    rk, ch = t[1], t[2]
    if len(ch) < 1 or rk < 0:
        return False
    for c in ch:
        if not tree_valid(c):
            return False
        cr = tree_rk(c)
        if cr is not None and cr <= rk:
            return False
    return True


def tree_relabel(t, fn):
    if t[0] == 'L':
        return t
    return ('I', fn(t[1]), tuple(tree_relabel(c, fn) for c in t[2]))


def tree_le_nu(s, t, nu):
    # Definition 7 of Chopra (2612.47880v1): s <=_T^nu t over Q = 2bar (antichain: p <= q iff p == q)
    if s[0] == 'L':
        if t[0] == 'L':
            return s[1] == t[1]
        return any(tree_le_nu(s, tj, nu) for tj in t[2])
    else:
        if t[0] == 'L':
            return False
        beta, s_ch = s[1], s[2]
        gamma, t_ch = t[1], t[2]
        nb = nu[beta]
        if nb <= gamma:
            return all(tree_le_nu(si, t, nu) for si in s_ch)
        else:
            return any(tree_le_nu(s, tj, nu) for tj in t_ch)


def depseq_valid(x):
    if len(x) < 1:
        return False
    for i, xi in enumerate(x):
        if not tree_valid(xi):
            return False
        if any(r >= i for r in tree_ranks(xi)):
            return False
    return True


def depseq_measure(x):
    all_r = set()
    for xi in x:
        all_r |= tree_ranks(xi)
    return (len(all_r), len(x))


def depseq_unfold(x, k):
    # Definition 12 of Chopra (2612.47880v1)
    n = len(x)
    assert n >= 2 and k >= 1
    Ys = []
    for i in range(1, n):
        xi = x[i]
        if xi[0] == 'I' and xi[1] == 0:
            Ys.append(list(xi[2]) * k)
        else:
            Ys.append([xi])
    lam = {}
    pi = []
    flat = []
    for idx_y, Y in enumerate(Ys):
        r = idx_y + 1
        for tree in Y:
            pi.append(r)
            flat.append(tree)
        lam[r] = len(flat) - 1
    xk = tuple(tree_relabel(tr, lambda r: lam[r]) for tr in flat)
    return xk, lam, pi


def depseq_le(x, y, plus=False):
    # Exact backtracking search for weakly increasing nu : |x| -> |y| witnessing x <= y (or x <=^+ y)
    nx, ny = len(x), len(y)
    leaf_y = [j for j in range(ny) if y[j][0] == 'L']
    leaf_set = set(leaf_y)
    start_val = 1 if plus else 0
    if start_val >= ny:
        return None
    nu = [0] * nx

    def bt(i, lo, used_leaf):
        if i == nx:
            return tuple(nu)
        for j in range(lo, ny):
            if j in leaf_set and j in used_leaf:
                continue
            nu[i] = j
            if tree_le_nu(x[i], y[j], nu):
                nxt_used = used_leaf | {j} if j in leaf_set else used_leaf
                res = bt(i + 1, j, nxt_used)
                if res is not None:
                    return res
        return None

    return bt(0, start_val, frozenset())


# Ordinal notation system Gamma_0 (Definitions 22-23 of Chopra)
# Terms: ('0',), ('phi', s, t), ('sum', (t0, t1, ...))
def g0_summands(t):
    if t[0] == '0':
        return ()
    if t[0] == 'phi':
        return (t,)
    return t[1]


def g0_lt(s, t):
    if s == t:
        return False
    if s[0] == 'phi' and t[0] == 'phi':
        s0, s1 = s[1], s[2]
        t0, t1 = t[1], t[2]
        if g0_lt(s0, t0):
            return g0_lt(s1, t)
        if s0 == t0:
            return g0_lt(s1, t1)
        return g0_lt(s, t1)
    # (N2): lexicographic on summands
    ss, ts = g0_summands(s), g0_summands(t)
    for a, b in zip(ss, ts):
        if a != b:
            return g0_lt(a, b)
    return len(ss) < len(ts)


def g0_le(s, t):
    return s == t or g0_lt(s, t)


def g0_args(t):
    if t[0] == 'phi':
        return (t[1], t[2])
    ts = t[1]
    t1 = ts[1] if len(ts) == 2 else ('sum', ts[1:])
    return (ts[0], t1)


def g0_embed_e(t):
    # Definition 26-27 of Chopra
    Z = ('0',)
    D = {Z, t}
    stack = [t]
    while stack:
        u = stack.pop()
        if u != Z:
            a, b = g0_args(u)
            for w in (a, b):
                if w not in D:
                    D.add(w)
                    stack.append(w)
    # Sort D using g0_lt
    from functools import cmp_to_key
    ordered = sorted(D, key=cmp_to_key(lambda a, b: -1 if g0_lt(a, b) else (1 if g0_lt(b, a) else 0)))
    deltas = [Z, Z] + ordered
    idx = {d: i + 2 for i, d in enumerate(ordered)}
    x = []
    for i, di in enumerate(deltas):
        if di == Z:
            x.append(('L', '+'))
        else:
            a0, b0 = g0_args(di)
            a, b = idx[a0], idx[b0]
            r = 0 if di[0] == 'sum' else 1
            x.append(('I', r, (('I', a, (('L', '+'),)), ('I', b, (('L', '-'),)))))
    return tuple(x), deltas


def oracle_chopra_47880():
    # 4A. Verify Chopra Example 16 unfolding and Lemma 13/14/15!
    LP, LM = ('L', '+'), ('L', '-')
    ex16 = (
        LP,
        ('I', 0, (LM,)),
        ('I', 0, (('I', 1, (LP,)), LM)),
        LP,
        ('I', 1, (('I', 2, (('I', 3, (LP,)), LM)), ('I', 2, (('I', 3, (LM,)), LP)))),
    )
    assert depseq_valid(ex16) and depseq_measure(ex16) == (4, 5)
    ex16_u3, lam, pi = depseq_unfold(ex16, 3)
    assert depseq_valid(ex16_u3) and depseq_measure(ex16_u3) == (3, 11)
    assert lam == {1: 2, 2: 8, 3: 9, 4: 10}
    assert depseq_le(ex16_u3, ex16, plus=True) is not None  # Lemma 13
    ex16_u3_u1, _, _ = depseq_unfold(ex16_u3, 1)
    assert depseq_measure(ex16_u3_u1) == (3, 10)  # Example 16 exact match!

    # 4B. Build 14 canonical terms in Gamma_0 from 0 up to phi(phi(1,0), 0) (= phi(eps_0, 0))!
    Z = ('0',)
    ONE = ('phi', Z, Z)
    TWO = ('sum', (ONE, ONE))
    THREE = ('sum', (ONE, ONE, ONE))
    W = ('phi', Z, ONE)
    W_P_1 = ('sum', (W, ONE))
    W_2 = ('sum', (W, W))
    W_W = ('phi', Z, W)
    EPS0 = ('phi', ONE, Z)
    EPS0_P_1 = ('sum', (EPS0, ONE))
    PHI1_W1 = ('phi', ONE, W_P_1)
    EX28 = ('sum', (PHI1_W1, W, ONE))
    PHI2_0 = ('phi', TWO, Z)
    PHI_W_0 = ('phi', W, Z)
    PHI_EPS0_0 = ('phi', EPS0, Z)

    terms = [Z, ONE, TWO, THREE, W, W_P_1, W_2, W_W, EPS0, EPS0_P_1, PHI1_W1, EX28, PHI2_0, PHI_W_0, PHI_EPS0_0]
    # Verify strict linear ordering (Lemma 24)
    for i in range(len(terms)):
        for j in range(len(terms)):
            assert g0_lt(terms[i], terms[j]) == (i < j), f"Order fail at {i},{j}"

    # Verify Example 28 length (8) and validity
    e_ex28, _ = g0_embed_e(EX28)
    assert len(e_ex28) == 8 and depseq_valid(e_ex28)

    # Embed all 15 terms and test ALL 225 pairs for:
    # (1) Theorem 30 (order-reflection): e(s) <= e(t) ==> s <= t!
    # (2) Check whether e is strictly order-reflecting (NOT order-preserving on some s < t!)
    embs = [g0_embed_e(t)[0] for t in terms]
    for emb in embs:
        assert depseq_valid(emb)
    reflection_violations = 0
    non_preserving_pairs = 0
    for i in range(len(terms)):
        for j in range(len(terms)):
            le_emb = depseq_le(embs[i], embs[j]) is not None
            if le_emb and i > j:
                reflection_violations += 1
            if i < j and not le_emb:
                non_preserving_pairs += 1
    assert reflection_violations == 0

    # 4C. Test Lemma 14 (pigeonhole lifting) and Lemma 13 + 15 on unfoldings of e(EX28) and e(EPS0):
    u_ex28_k2, _, _ = depseq_unfold(e_ex28, 2)
    assert depseq_measure(u_ex28_k2) < depseq_measure(e_ex28)
    assert depseq_le(u_ex28_k2, e_ex28, plus=True) is not None
    # Verify Lemma 14: e(W_P_1)[k] <=^+ e(EX28) with k = |e(EX28)| = 8 implies e(W_P_1) <= e(EX28)
    e_wp1 = embs[5]
    u_wp1_k8, _, _ = depseq_unfold(e_wp1, len(e_ex28))
    if depseq_le(u_wp1_k8, e_ex28, plus=True) is not None:
        assert depseq_le(e_wp1, e_ex28) is not None

    # Record exact unfolding sequence length & measure for e(EX28)
    return {
        "ex16_measures_exact": [depseq_measure(ex16), depseq_measure(ex16_u3), depseq_measure(ex16_u3_u1)],
        "gamma0_terms_tested": len(terms),
        "gamma0_pairs_tested": len(terms) ** 2,
        "thm30_order_reflection_violations": reflection_violations,
        "non_order_preserving_pairs_of_e": non_preserving_pairs,
        "ex28_depseq_len": len(e_ex28),
        "ex28_measure": depseq_measure(e_ex28),
        "ex28_unfold_k2_measure": depseq_measure(u_ex28_k2),
    }


# =============================================================================
# 5. arXiv:2612.47081v1 Franz-Parisi-Ricci-Tersenghi (Dyson/KAS RSB)
# =============================================================================
def oracle_dyson_rsb_47081():
    # 5A. Exact Tree-Haar Diagonalization of the Dyson Hierarchical Coupling-Variance Matrix V_ij!
    # On N = 2^n (test n = 3 => N = 8) with parameter t = 2^{-rho} (test exact rational t = 1/4, i.e., rho = 2,
    # and t = 1/3, i.e., rho = log_2(3) in (1, 2)!):
    # v_{ij} = t^k - t^{n+1} where 2^k is smallest aligned dyadic block containing i != j (k in 1..n), and v_{ii} = 0.
    N = 8
    n = 3
    haar = [
        [1, 1, 1, 1, 1, 1, 1, 1],
        [1, 1, 1, 1, -1, -1, -1, -1],
        [1, 1, -1, -1, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 1, -1, -1],
        [1, -1, 0, 0, 0, 0, 0, 0],
        [0, 0, 1, -1, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, -1, 0, 0],
        [0, 0, 0, 0, 0, 0, 1, -1],
    ]
    haar_spectra = {}
    for label, t in [("t=1/4 (rho=2)", Fraction(1, 4)), ("t=1/3 (rho=log2 3)", Fraction(1, 3))]:
        V = [[Fraction(0)] * N for _ in range(N)]
        for i in range(N):
            for j in range(N):
                if i == j:
                    continue
                # smallest dyadic block size 2^k containing i and j => k = bit_length(i ^ j)
                k = (i ^ j).bit_length()
                V[i][j] = t ** k - t ** (n + 1)
        eigs = []
        for hvec in haar:
            hv = [sum(V[i][j] * hvec[j] for j in range(N)) for i in range(N)]
            # Find ratio hv[i] / hvec[i] where hvec[i] != 0
            nz = [i for i in range(N) if hvec[i] != 0]
            lam = hv[nz[0]] / hvec[nz[0]]
            assert all(hv[i] == lam * hvec[i] for i in range(N)), "Not a Haar eigenvector!"
            eigs.append(str(lam))
        # Also verify exact row-sum identity S_n < S_inf = t / (2 - 4t) = 1 / (2*(2^{rho-1}-1))!
        # Wait: 2^{rho-1} = 1/(2t), so 1/(2*(1/(2t)-1)) = t / (1 - 2t)!
        # Check: sum_{k=1}^inf 2^{k-1} t^k = t / (1 - 2t) = 1 / (2*(2^{rho-1} - 1))!
        row_sum = sum(V[0])
        s_inf = t / (1 - 2 * t)
        assert row_sum < s_inf and row_sum == sum((2 ** (k - 1)) * (t ** k - t ** (n + 1)) for k in range(1, n + 1))
        haar_spectra[label] = {"eigenvalues": eigs, "row_sum": str(row_sum), "S_inf": str(s_inf)}

    # 5B. Exact Tile-Induction Crossing Table x_j = 1 - sigma^j > sigma (Appendix D.4 & Appendix J):
    # Recall sigma = rho / 2 in (1/2, 1); crossing condition x_j > sigma <=> sigma^j + sigma < 1.
    tile_table = []
    for num, den in [(6, 5), (5, 4), (4, 3), (7, 5), (3, 2), (8, 5), (7, 4), (9, 5), (19, 10)]:
        rho = Fraction(num, den)
        sigma = rho / 2
        alpha = rho - 1
        e = 2 - rho
        # Verify exact algebra e + alpha * (1 - sigma^j) - (1 - sigma^{j+1}) == (1 - sigma) * sigma^j
        j = 1
        while sigma ** j + sigma >= 1:
            xj = 1 - sigma ** j
            xj1 = 1 - sigma ** (j + 1)
            assert e + alpha * xj - xj1 == (1 - sigma) * (sigma ** j)
            j += 1
        x_cross = 1 - sigma ** j
        gap = x_cross - sigma
        assert gap > 0
        tile_table.append({
            "rho": str(rho),
            "sigma": str(sigma),
            "j_star": j,
            "x_j_star": str(x_cross),
            "margin_over_sigma": str(gap),
        })
    # Specifically verify Appendix J exact values at rho = 3/2 (sigma = 3/4):
    assert [str(1 - Fraction(3, 4) ** j) for j in range(1, 6)] == ["1/4", "7/16", "37/64", "175/256", "781/1024"]

    # 5C. Exact Gram-Matrix Negative-Overlap Obstruction (Appendix I):
    # For any m+1 spin vectors in {-1,+1}^N: sum_{i,j} q_{ij} = (1/N) ||sum sigma^i||^2 >= 0
    # => if all off-diagonal q_{ij} <= -c, then (m+1)(1 - m*c) >= 0 => c <= 1/m!
    # Check exact rational contradiction at c = 1/m + eps:
    gram_bounds = []
    for m in (2, 3, 4, 5):
        c_break = Fraction(1, m) + Fraction(1, 100)
        gram_sum_ub = (m + 1) * (1 - m * c_break)
        assert gram_sum_ub < 0
        gram_bounds.append({"m": m, "max_uniform_neg_overlap": f"-1/{m}", "ub_at_break": str(gram_sum_ub)})

    # 5D. Exact Finite-N (N = 4, 16 spin configs) Verification of Brascamp-Lieb Bound Var_*(|q|) <= 2 E[Var_th(|q|)]
    # and Lemma 2 Bound V_N <= 5 * chi_N / N on exact Dyson N = 4 ensemble (deterministic pseudo-random Gaussian quadrature / MC):
    import random
    rng = random.Random(20270101)
    configs = [[1 if (mask >> i) & 1 else -1 for i in range(4)] for mask in range(16)]
    # Exact pairwise overlap matrix Q[a][b]
    Qmat = [[sum(configs[a][i] * configs[b][i] for i in range(4)) / 4.0 for b in range(16)] for a in range(16)]
    # Dyson N=4 (n=2), rho=3/2: pairs (0,1),(2,3) at d=2 => v = 2^{-3/2} - 8^{-3/2}; cross pairs at d=4 => v = 4^{-3/2} - 8^{-3/2}
    edges = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    rho_f = 1.5
    v_edge = []
    for (i, j) in edges:
        d = 2 if (i // 2 == j // 2) else 4
        v_edge.append(d ** (-rho_f) - 8.0 ** (-rho_f))
    beta = 1.5
    H_field = 0.4
    samples = 4000
    eq_abs_q = []
    var_th_abs_q = []
    eq2_list = []
    eq_list = []
    chi_list = []
    for _ in range(samples):
        J = [rng.gauss(0.0, math.sqrt(ve)) for ve in v_edge]
        z = [rng.gauss(0.0, 1.0) for _ in range(4)]
        # Compute exact Gibbs distribution over all 16 spin configs
        en = []
        for c in configs:
            e_val = sum(J[k] * c[edges[k][0]] * c[edges[k][1]] for k in range(6)) + H_field * sum(z[i] * c[i] for i in range(4))
            en.append(beta * e_val)
        mx = max(en)
        w = [math.exp(e_val - mx) for e_val in en]
        Z = sum(w)
        p = [wi / Z for wi in w]
        # Exact thermal averages over two independent replicas:
        m_abs_q = 0.0
        m_q2 = 0.0
        m_q = 0.0
        for a in range(16):
            pa = p[a]
            for b in range(16):
                pab = pa * p[b]
                qab = Qmat[a][b]
                m_abs_q += pab * abs(qab)
                m_q2 += pab * qab * qab
                m_q += pab * qab
        eq_abs_q.append(m_abs_q)
        var_th_abs_q.append(m_q2 - m_abs_q * m_abs_q)
        eq2_list.append(m_q2)
        eq_list.append(m_q)
        # Compute exact spin covariance matrix C_ij = <s_i s_j> - m_i m_j and chi_N = (1/N) tr(C^2)
        mag = [sum(p[a] * configs[a][i] for a in range(16)) for i in range(4)]
        tr_c2 = 0.0
        for i in range(4):
            for j in range(4):
                cij = sum(p[a] * configs[a][i] * configs[a][j] for a in range(16)) - mag[i] * mag[j]
                tr_c2 += cij * cij
        chi_list.append(tr_c2 / 4.0)

    mean_abs_q = sum(eq_abs_q) / samples
    mean_q2 = sum(eq2_list) / samples
    mean_q = sum(eq_list) / samples
    var_star_abs_q = mean_q2 - mean_abs_q ** 2
    mean_var_th_abs_q = sum(var_th_abs_q) / samples
    V_N = mean_q2 - mean_q ** 2
    chi_N_over_N = (sum(chi_list) / samples) / 4.0
    assert var_star_abs_q <= 2.0 * mean_var_th_abs_q + 1e-6, "Brascamp-Lieb bound violated!"
    assert V_N <= 5.0 * chi_N_over_N + 1e-6, "Lemma 2 bound violated!"

    return {
        "dyson_haar_spectra_N8": haar_spectra,
        "tile_induction_table": tile_table,
        "gram_obstruction_bounds": gram_bounds,
        "finite_N4_bl_check": {
            "var_star_abs_q": round(var_star_abs_q, 6),
            "two_E_var_th_abs_q": round(2.0 * mean_var_th_abs_q, 6),
            "ratio_var_star_over_E_var_th": round(var_star_abs_q / mean_var_th_abs_q, 4),
            "V_N": round(V_N, 6),
            "five_chi_N_over_N": round(5.0 * chi_N_over_N, 6),
            "both_bounds_hold": True,
        },
    }


def main():
    report = {
        "portal1_trellis3": oracle_trellis3(),
        "portal2_dsarho": oracle_dsarho(),
        "portal3_polysatelim": oracle_polysatelim(),
        "portal4_chopra_47880": oracle_chopra_47880(),
        "portal5_dyson_rsb_47081": oracle_dyson_rsb_47081(),
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
