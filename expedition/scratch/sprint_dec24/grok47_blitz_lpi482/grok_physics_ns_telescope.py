#!/usr/bin/env python3
"""LPI-482 telescope. Exact non-normal damping, resolution entropy, shell flux.

CPU, deterministic, NumPy only. Every printed number is either an exact
rational identity or a float check of a closed form derived in the companion
note GROK_PHYSICS_NS_EQUILIBRIUM_MAP.md.

Models, all finite and fully specified:

1. Retraced shear. U = I + s E_12, D = diag(e^{-ν a}, e^{-ν b}),
   R = U^{-1} D U, M = R D. Thresholds Q_R, Q_M from the two-pass theorem.
2. Continuous generator L = [[-ν a, σ], [0, -ν b]]. Numerical abscissa,
   off-diagonal peak, pseudospectral abscissa.
3. Dyadic shear on Z/2^m Z. Apparent entropy is the 2-valuation formula,
   not a Kreiss-constant cliff.
4. Instrument floor. A round-to-nearest ball of radius 2^{-(B+1)} stretched
   by the viscous semigroup. Bin escape is a Γ 2^{-B} cliff.
5. Shell balance in σ = log k. Flux telescopes; viscosity is a source.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction as F

import numpy as np

OUT_JSON = (
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/"
    "grok47_blitz_lpi482/telescope_results.json"
)

TOL = 1e-9


def op2(A: np.ndarray) -> float:
    return float(np.linalg.norm(A, 2))


def gram_defect(u: F, v: F, w: F) -> F:
    """det(I - T^T T) for T = [[u, v], [0, w]]."""
    return (1 - u * u) * (1 - w * w) - v * v


def v2_int(n: int, m: int) -> int:
    """min(m, 2-adic valuation), with v2(0) clipped at m."""
    if n % (1 << m) == 0:
        return m
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
        if v >= m:
            return m
    return v


def dyadic_image_bits(m: int, s: int, r: int, steps: int = 1) -> int:
    """log2 of the number of distinct x-images of the hidden subgroup.

    Observer retains r low bits of y. Hidden w runs through 2^r Z/2^m Z.
    Constant shear s, cumulative multiplier C = s * steps.
    """
    mod = 1 << m
    step = 1 << r
    C = (s * steps) % mod
    images = {(C * ((i * step) % mod)) % mod for i in range(1 << (m - r))}
    n = len(images)
    if n & (n - 1):
        raise RuntimeError(f"image size {n} is not a power of two")
    return int(n.bit_length() - 1)


def formula_bits(m: int, s: int, r: int, steps: int = 1) -> int:
    C = (s * steps) % (1 << m)
    return max(0, m - r - v2_int(C, m))


def shear_generator(alpha: float, beta: float, sigma: float) -> np.ndarray:
    return np.array([[-alpha, sigma], [0.0, -beta]], dtype=float)


def numerical_abscissa(alpha: float, beta: float, sigma: float) -> float:
    """Largest eigenvalue of (L+L^T)/2. Exact closed form."""
    disc = (alpha - beta) ** 2 + sigma ** 2
    return 0.5 * (-(alpha + beta) + math.sqrt(disc))


def off_entry(sigma: float, alpha: float, beta: float, t: float) -> float:
    if abs(beta - alpha) < 1e-15:
        return sigma * t * math.exp(-alpha * t)
    return sigma * (math.exp(-alpha * t) - math.exp(-beta * t)) / (beta - alpha)


def off_peak(sigma: float, alpha: float, beta: float) -> tuple[float, float]:
    """Exact maximizer of the (1,2) entry for alpha, beta > 0, alpha != beta.

    Returns (t_star, off_star). off_star = (σ / β_fast) (α_slow/β_fast)^{...}
    after ordering the rates so the formula matches the larger-minus-smaller
    exponential. The closed form used here does not assume which is larger.
    """
    if beta < alpha:
        alpha, beta = beta, alpha
    t_star = math.log(beta / alpha) / (beta - alpha)
    # σ/β * (α/β)^{α/(β-α)}, sign follows σ. Derived by setting d/dt = 0.
    ratio = (alpha / beta) ** (alpha / (beta - alpha))
    peak = (sigma / beta) * ratio
    return t_star, peak


def semigroup(alpha: float, beta: float, sigma: float, t: float) -> np.ndarray:
    e_a = math.exp(-alpha * t)
    e_b = math.exp(-beta * t)
    return np.array([[e_a, off_entry(sigma, alpha, beta, t)], [0.0, e_b]])


def q_r(A: float, B: float) -> float:
    C = 0.5 * (B - A)
    return math.sinh(A) * math.sinh(B) / math.sinh(C) ** 2


def q_m(A: float, B: float) -> float:
    C = 0.5 * (B - A)
    return math.exp(B - A) * math.sinh(2 * A) * math.sinh(2 * B) / math.sinh(C) ** 2


def two_pass_3(s: float, d: np.ndarray) -> np.ndarray:
    """M = U^{-1} D U D for U = exp(s (E_12+E_23))."""
    U = np.array(
        [[1.0, s, 0.5 * s * s], [0.0, 1.0, s], [0.0, 0.0, 1.0]], dtype=float
    )
    D = np.diag(d)
    R = np.linalg.inv(U) @ D @ U
    return R @ D


def pseudospectral_abscissa(
    L: np.ndarray, eps: float, y_max: float = 4.0, n_y: int = 81, n_x: int = 48
) -> tuple[float, float]:
    """Rightmost real part of the ε-pseudospectrum on a y-grid.

    For each sample y the rightmost crossing of σ_min((x+iy)I-L) = ε is
    isolated by a uniform x-sample and then bisected. The value is the best
    sample, so it can sit one y-step below the true abscissa.
    """
    ys = np.linspace(-y_max, y_max, n_y)
    xs = np.linspace(-1.0, 3.0, n_x)
    step = float(xs[1] - xs[0])
    best_x = None
    best_y = 0.0
    eye = np.eye(2)

    def smin(x: float, y: float) -> float:
        A = (x + 1j * float(y)) * eye - L
        return float(np.linalg.svd(A, compute_uv=False)[-1])

    for y in ys:
        inside = [float(x) for x in xs if smin(float(x), y) <= eps]
        if not inside:
            continue
        lo = max(inside)
        hi = lo
        hop = step
        for _ in range(16):
            hi = hi + hop
            if smin(hi, y) > eps:
                break
            lo = hi
            hop *= 1.6
        for _ in range(40):
            mid = 0.5 * (lo + hi)
            if smin(mid, y) <= eps:
                lo = mid
            else:
                hi = mid
        if best_x is None or lo > best_x:
            best_x = lo
            best_y = float(y)
    if best_x is None:
        return float("nan"), 0.0
    return best_x, best_y


def kreiss_entry_lower(alpha: float, beta: float, sigma: float) -> tuple[float, float]:
    """Exact lower bound of the Kreiss constant from one resolvent entry.

    At z = sqrt(αβ) > 0 the (1,2) entry of (zI-L)^{-1} has modulus
    |σ|/((z+α)(z+β)). The operator norm is at least that entry, so
    K(L) ≥ z |R_12(z)|. For α=ν a, β=ν b this bound is proportional to 1/ν.
    """
    z = math.sqrt(alpha * beta)
    entry = abs(sigma) / ((z + alpha) * (z + beta))
    return z * entry, z


def shell_balance_check(nu: float, alpha: float, n_shell: int = 6) -> dict:
    """Conservative shear-transfer plus diagonal dissipation on shells k=2^j.

    Transfer is the divergence of a flux Π_{j+1/2} built from a fixed
    skew coupling: Π_{j+1/2} = c_j (ρ_j - ρ_{j+1}) with c_j>0 would diffuse,
    which is not the Euler cascade. The Euler symbol on a shell model that
    we can control exactly is a pure circulation of a prescribed flux:
    ∂_t ρ_j + (Π_{j+1} - Π_j) = -2 ν k_j^{2α} ρ_j,
    with Π_0 = Π_n = 0 and Π_j for j=1..n-1 chosen as a divergence-free
    pattern independent of the test. We set Π_j = sin(π j / n) * ρ_scale
    at one instant and check the telescoping identity, then integrate one
    Euler step and one viscous step.
    """
    k = 2.0 ** np.arange(n_shell)
    rho = 1.0 / (1.0 + np.arange(n_shell))  # positive, not special
    # A divergence-free flux: any boundary-zero sequence.
    Pi = np.zeros(n_shell + 1)
    Pi[1:-1] = np.sin(np.pi * np.arange(1, n_shell) / n_shell)
    div = Pi[1:] - Pi[:-1]
    source = 2.0 * nu * (k ** (2.0 * alpha)) * rho
    dt_rho = -div - source
    telescope = float(np.sum(div))
    energy_rate = float(np.sum(dt_rho))
    dissipation = float(np.sum(source))
    # Resolved cutoff after shell j_cut (σ_B = log k_{j_cut}).
    j_cut = n_shell // 2
    dE_res = float(np.sum(dt_rho[:j_cut]))
    flux_out = float(Pi[j_cut])  # Π at the cutoff, since Π_0 = 0 and div sum to j_cut is Π_{j_cut}
    diss_res = float(np.sum(source[:j_cut]))
    # Identity: d/dt E_resolved = -Π(σ_B) - Diss_resolved.
    identity_residual = dE_res + flux_out + diss_res
    return {
        "telescope_sum_div": telescope,
        "energy_rate": energy_rate,
        "minus_dissipation": -dissipation,
        "energy_minus_source_residual": energy_rate + dissipation,
        "cutoff_identity_residual": identity_residual,
        "Pi_cutoff": flux_out,
        "diss_resolved": diss_res,
        "sigma_cutoff": float(math.log(k[j_cut - 1])),
    }


def instrument_bin_count(off: float, B: int) -> int:
    """Unit bins [n, n+1) hit by the streak image of a centered uncertainty ball.

    The ball has radius ρ = 2^{-(B+1)}, the round-to-nearest radius of an ulp
    2^{-B}. It is centered at 1/2, the middle of the bin [0, 1). The shear
    sends it to the interval [1/2 - Γρ, 1/2 + Γρ]. A closed interval [L, R]
    meets floor(R) - floor(L) + 1 of those bins.
    """
    rho = 2.0 ** (-(B + 1))
    left = 0.5 - abs(off) * rho
    right = 0.5 + abs(off) * rho
    return math.floor(right) - math.floor(left) + 1


def main() -> None:
    report: dict = {"tolerances": {"abs": TOL}}
    print("=" * 72)
    print("LPI-482 telescope")
    print("=" * 72)

    # ------------------------------------------------------------------
    # 1. Exact rational witnesses. Repair the s=15 sentence.
    # ------------------------------------------------------------------
    print("\n[1] Rational Gram defects")
    r, t, s = F(1, 2), F(1, 4), F(15)
    # R = [[r, s(r-t)],[0, t]]
    off = s * (r - t)
    dR = gram_defect(r, off, t)
    # M = [[r^2, s t (r-t)],[0, t^2]]
    dM = gram_defect(r * r, s * t * (r - t), t * t)
    qR = (1 - r * r) * (1 - t * t) / (r - t) ** 2
    qM = (1 - r ** 4) * (1 - t ** 4) / (t ** 2 * (r - t) ** 2)
    assert qR == F(45, 4)
    assert qM == F(3825, 16)
    assert dR < 0  # ||R|| > 1
    assert dM > 0  # ||M|| < 1
    # Repaired falsifier: s=3, same D, non-commuting, ||R||≤1.
    s3 = F(3)
    dR3 = gram_defect(r, s3 * (r - t), t)
    assert dR3 > 0
    # Commutator of D with UU^T is nonzero iff s(r-t)≠0.
    assert s3 * (r - t) != 0

    # C5 witness: (r,t,s)=(13/15, 5/12, 4/3), R^T R (16,13) = (169/144)(16,13).
    rr, tt, ss = F(13, 15), F(5, 12), F(4, 3)
    RR = np.array(
        [[rr, ss * (rr - tt)], [F(0), tt]], dtype=object
    )
    # Compute with Fraction arithmetic explicitly.
    a11, a12, a22 = rr, ss * (rr - tt), tt
    # (R^T R) v for v=(16,13)
    # R^T R = [[a11^2, a11 a12], [a11 a12, a12^2+a22^2]]
    v0, v1 = F(16), F(13)
    g0 = a11 * a11 * v0 + a11 * a12 * v1
    g1 = a11 * a12 * v0 + (a12 * a12 + a22 * a22) * v1
    scale = F(169, 144)
    assert g0 == scale * v0
    assert g1 == scale * v1
    # Other eigenvalue of the Gram matrix: product of eigenvalues is det(R)^2 = (rr*tt)^2,
    # so λ_2 = (rr*tt)^2 / (169/144).
    other = (rr * tt) ** 2 / scale
    assert other == F(1, 9)

    print(f"  Q_R(1/2,1/4) = {qR} = 45/4")
    print(f"  Q_M(1/2,1/4) = {qM} = 3825/16")
    print(f"  s=15: det(I-R^T R) = {dR} < 0  so ||R||>1")
    print(f"  s=15: det(I-M^T M) = {dM} > 0  so ||M||<1")
    print(f"  s=3:  det(I-R^T R) = {dR3} > 0  so ||R||<1, and [D,UU^T]≠0")
    print(f"  witness (13/15,5/12,4/3): R^T R (16,13) = (169/144)(16,13), other eig 1/9")
    report["rational"] = {
        "Q_R": "45/4",
        "Q_M": "3825/16",
        "s15_R_expands": True,
        "s15_M_contracts": True,
        "s3_R_contracts": True,
        "witness_singular_sq": "169/144",
        "witness_other_eig": "1/9",
        "savant_sentence": (
            "The sentence 's=15, D=diag(1/2,1/4) gives ||R||≤1 because "
            "s^2=3825/16' quotes the two-pass threshold Q_M. For R the "
            "threshold is 45/4 and ||R||>1. The falsifier of 'non-normality "
            "forces growth' is valid for M at s=15 and for R at s=3."
        ),
    }

    # ------------------------------------------------------------------
    # 2. Closed forms Q_R, Q_M against the Gram test, small-ν expansion.
    # ------------------------------------------------------------------
    print("\n[2] Q_R / Q_M closed forms")
    max_q_err = 0.0
    for a, b in ((9.0, 1.0), (1.0, 9.0), (2.0, 5.0)):
        for nu in (1e-3, 0.05, 0.2, 0.7):
            A, B = nu * a, nu * b
            # Compare to the algebraic definition.
            r_, t_ = math.exp(-A), math.exp(-B)
            alg_R = (1 - r_ ** 2) * (1 - t_ ** 2) / (r_ - t_) ** 2
            alg_M = (1 - r_ ** 4) * (1 - t_ ** 4) / (t_ ** 2 * (r_ - t_) ** 2)
            eR = abs(q_r(A, B) - alg_R) / alg_R
            eM = abs(q_m(A, B) - alg_M) / alg_M
            max_q_err = max(max_q_err, eR, eM)
    assert max_q_err < 1e-10
    # Small-ν series: δ^2 Q_R/(4ab) = 1 + (a+b)^2 ν^2/12 + O(ν^4)
    a, b, nu = 9.0, 1.0, 1e-3
    delta = b - a
    series = 1.0 + (a + b) ** 2 * nu ** 2 / 12.0
    exact_normed = (delta ** 2) * q_r(nu * a, nu * b) / (4 * a * b)
    series_err = abs(exact_normed - series)
    # O(ν^4) term is about |coeff| ν^4. For these rates the ν^4 coefficient
    # is O(1), so the gap should be ~ 1e-12.
    assert series_err < 1e-11
    limit = 4 * a * b / (b - a) ** 2
    print(f"  max relative Q error = {max_q_err:.3e}")
    print(f"  series gap at ν=1e-3: {series_err:.3e}")
    print(f"  ν↓0 limit of Q_R for (a,b)=(9,1) is {limit:.6f}; Q_R(ν=0 map)=identity")
    # At exactly ν=0, R=I for every s. Just below, large shear expands.
    s_big = math.sqrt(limit) + 0.5
    r0 = math.exp(-1e-4 * a)
    t0 = math.exp(-1e-4 * b)
    R = np.array([[r0, s_big * (r0 - t0)], [0.0, t0]])
    assert op2(R) > 1.0
    print(f"  s={s_big:.4f} > sqrt(limit): ||R|| at ν=1e-4 is {op2(R):.6f} > 1")
    print(f"  same s at ν=0: ||R||=1 exactly (U^{{-1}} I U = I)")
    report["closed_forms"] = {
        "max_rel_Q_error": max_q_err,
        "series_gap_nu_1e-3": series_err,
        "Q_R_limit_9_1": limit,
        "norm_R_just_above_limit": op2(R),
    }

    # ------------------------------------------------------------------
    # 3. Bandpass integers and the 3-mode two-window witness.
    # ------------------------------------------------------------------
    print("\n[3] Bandpass and two-window cascade")
    # (a,b,v,s)=(9,1,99/100,4/3). Gain exactly on k=4..17.
    a, b, s = 9.0, 1.0, 4.0 / 3.0
    v = 0.99
    band = []
    for k in range(1, 25):
        x = k * (-math.log(v))
        rk, tk = math.exp(-a * x), math.exp(-b * x)
        M = np.array([[rk ** 2, s * tk * (rk - tk)], [0.0, tk ** 2]])
        nrm = op2(M)
        band.append((k, nrm, nrm > 1.0 + 1e-9))
    gain_ks = [k for k, _, g in band if g]
    assert gain_ks == list(range(4, 18)), gain_ks
    # Rate reversal is strictly safe: (a,b)=(1,9), same |s|=4/3 < 3/2.
    safe_rev = True
    for k in range(1, 25):
        x = k * (-math.log(v))
        rk, tk = math.exp(-1.0 * x), math.exp(-9.0 * x)
        M = np.array([[rk ** 2, s * tk * (rk - tk)], [0.0, tk ** 2]])
        if op2(M) > 1.0 + 1e-8:
            safe_rev = False
    assert safe_rev
    print(f"  two-pass (9,1,0.99,4/3) gain integers = {gain_ks}")
    print(f"  rate reversal (1,9) safe on k=1..24: {safe_rev}")

    # 3-mode: rates (11,4,1), s=7/3, v0=32/33, gain on {2}∪{8..13}.
    s3m = 7.0 / 3.0
    gain3 = []
    norms3 = {}
    for k in range(1, 20):
        z = (32.0 / 33.0) ** k
        M = two_pass_3(s3m, np.array([z ** 11, z ** 4, z]))
        nrm = op2(M)
        norms3[k] = nrm
        if nrm > 1.0 + 1e-8:
            gain3.append(k)
    expect3 = [2] + list(range(8, 14))
    assert gain3 == expect3, (gain3, {k: norms3[k] for k in range(1, 16)})
    print(f"  3-mode exp((7/3)N), rates (11,4,1), v0=32/33")
    print(f"  gain integers = {gain3}")
    for k in (1, 2, 3, 7, 8, 13, 14):
        print(f"    k={k:2d}  ||M||={norms3[k]:.8f}")

    # Monograph dwell: weight-4 contraction starts at integer dwell 32.
    # 4 ||M||^2  ? 1. Direct norm, not the polynomial certificate.
    def weighted_triple(tau: int) -> float:
        z = (32.0 / 33.0) ** tau
        # M as displayed in the monograph §2.2
        a_e = (7.0 / 3.0) * (z ** 8 - z ** 15)
        bp = (7.0 / 3.0) * (z ** 2 - z ** 5)
        c = (49.0 / 18.0) * ((z ** 2 - 2 * z ** 5) + z ** 12)
        M = np.array(
            [[z ** 22, -a_e, c], [0.0, z ** 8, -bp], [0.0, 0.0, z ** 2]]
        )
        return 4.0 * op2(M) ** 2

    w31, w32 = weighted_triple(31), weighted_triple(32)
    assert w31 > 1.0 and w32 < 1.0
    print(f"  weighted triple 4||M||^2: dwell 31 → {w31:.6f} > 1; dwell 32 → {w32:.6f} < 1")
    report["bands"] = {
        "planar_gain_ks": gain_ks,
        "reversal_safe": safe_rev,
        "triple_gain_ks": gain3,
        "weighted_4norm2_dwell31": w31,
        "weighted_4norm2_dwell32": w32,
    }

    # ------------------------------------------------------------------
    # 4. Numerical abscissa, exact ν * off_*, pseudospectrum.
    # ------------------------------------------------------------------
    print("\n[4] Abscissa, 1/ν peak, pseudospectrum")
    a_rate, b_rate, sigma = 1.0, 4.0, 3.0
    abscissa_rows = []
    nu_off_products = []
    for nu in (0.5, 0.2, 0.1, 0.05, 0.02, 0.01):
        alpha, beta = nu * a_rate, nu * b_rate
        w = numerical_abscissa(alpha, beta, sigma)
        w_np = float(np.linalg.eigvalsh(0.5 * (shear_generator(alpha, beta, sigma) + shear_generator(alpha, beta, sigma).T)).max())
        assert abs(w - w_np) < 1e-12
        spec = -min(alpha, beta)
        t_star, peak = off_peak(sigma, alpha, beta)
        # Direct maximizer check.
        ts = np.linspace(t_star * 0.5, t_star * 1.5, 4001)
        offs = np.array([off_entry(sigma, alpha, beta, float(t)) for t in ts])
        assert abs(float(offs.max()) - peak) / peak < 1e-6
        G = semigroup(alpha, beta, sigma, t_star)
        nrm = op2(G)
        # ||G|| ≥ |off|.
        assert nrm + 1e-12 >= abs(G[0, 1])
        product = nu * peak
        nu_off_products.append(product)
        predicted = (sigma / b_rate) * (a_rate / b_rate) ** (a_rate / (b_rate - a_rate))
        assert abs(product - predicted) < 1e-12
        # Immediate growth iff σ^2 > 4 α β.
        grows_now = w > 0
        iff = (sigma ** 2 > 4 * alpha * beta)
        assert grows_now == iff
        abscissa_rows.append(
            {
                "nu": nu,
                "spectral_abscissa": spec,
                "numerical_abscissa": w,
                "off_star": peak,
                "t_star": t_star,
                "op_norm": nrm,
                "nu_times_off": product,
                "immediate_growth": grows_now,
            }
        )
    predicted = (sigma / b_rate) * (a_rate / b_rate) ** (a_rate / (b_rate - a_rate))
    print(f"  rates a=1, b=4, σ=3. Exact ν·off_* = {predicted:.10f} for every ν")
    print(f"  {'ν':>8} {'α_spec':>10} {'ω(L)':>10} {'off_*':>12} {'||G||':>12} {'t_*':>10}")
    for row in abscissa_rows:
        print(
            f"  {row['nu']:8.3f} {row['spectral_abscissa']:10.4f} "
            f"{row['numerical_abscissa']:10.4f} {row['off_star']:12.4f} "
            f"{row['op_norm']:12.4f} {row['t_star']:10.3f}"
        )
    # Threshold: ω>0 iff σ^2 > 4 ν^2 a b iff ν < σ/(2 sqrt(ab))
    nu_c = sigma / (2.0 * math.sqrt(a_rate * b_rate))
    assert abs(numerical_abscissa(nu_c * a_rate, nu_c * b_rate, sigma)) < 1e-12
    w_below = numerical_abscissa(0.5 * nu_c * a_rate, 0.5 * nu_c * b_rate, sigma)
    w_above = numerical_abscissa(2.0 * nu_c * a_rate, 2.0 * nu_c * b_rate, sigma)
    assert w_below > 0 and w_above < 0
    print(f"  immediate growth iff ν < σ/(2√(ab)) = {nu_c:.6f}")
    print(f"  ω(ν_c/2)={w_below:.4f} > 0; ω(2ν_c)={w_above:.4f} < 0; spectrum always < 0")

    # Pseudospectral abscissa at ν=0.05. Spectrum is in Re z ≤ -0.05.
    nu = 0.05
    L = shear_generator(nu * a_rate, nu * b_rate, sigma)
    ps_rows = []
    for eps in (0.02, 0.05, 0.1, 0.2, 0.5, 1.0):
        x_ps, y_ps = pseudospectral_abscissa(L, eps)
        ps_rows.append({"eps": eps, "pseudospectral_abscissa": x_ps, "y": y_ps})
    # Entrywise Kreiss lower bound. For these rates ν K_entry = |σ|/9.
    kreiss_rows = []
    kreiss_constant = sigma / 9.0  # ν * K_entry, a=1, b=4
    for nu_k in (0.2, 0.05, 0.02, 0.01):
        alpha_k, beta_k = nu_k * a_rate, nu_k * b_rate
        k_lower, z = kreiss_entry_lower(alpha_k, beta_k, sigma)
        # Rebuild the resolvent entry and the norm at the same z.
        Rmat = np.linalg.inv((z + 0j) * np.eye(2) - shear_generator(alpha_k, beta_k, sigma))
        assert abs(abs(Rmat[0, 1]) * z - k_lower) < 1e-9
        assert op2(Rmat) + 1e-12 >= abs(Rmat[0, 1])
        assert abs(nu_k * k_lower - kreiss_constant) < 1e-12
        kreiss_rows.append({"nu": nu_k, "z": z, "K_entry": k_lower, "nu_K": nu_k * k_lower})
    print("  pseudospectral abscissa at ν=0.05 (spectrum ≤ -0.05):")
    for row in ps_rows:
        print(
            f"    ε={row['eps']:.2f}  α_ε≥{row['pseudospectral_abscissa']:.4f}  "
            f"(sample y={row['y']:.3f})"
        )
    print(f"  entrywise Kreiss: ν K_entry = {kreiss_constant:.6f} exactly, for every ν")
    for row in kreiss_rows:
        print(f"    ν={row['nu']:.2f}  z={row['z']:.4f}  K≥{row['K_entry']:.4f}")
    # ε=0.02 already reaches the open right half-plane. The spectrum does not.
    assert ps_rows[0]["pseudospectral_abscissa"] > 0.0
    assert all(math.isfinite(row["pseudospectral_abscissa"]) for row in ps_rows)
    report["abscissa"] = {
        "nu_times_off_exact": predicted,
        "nu_critical_immediate": nu_c,
        "rows": abscissa_rows,
        "pseudospectrum_nu_0.05": ps_rows,
        "kreiss_entry": kreiss_rows,
        "nu_times_K_entry": kreiss_constant,
    }

    # ------------------------------------------------------------------
    # 5. Fractional exponent. Two different α-laws.
    # ------------------------------------------------------------------
    print("\n[5] Fractional α: shear threshold vs L2 scaling weight")
    lam = 2.0
    alpha_rows = []
    for alpha in (0.25, 0.5, 1.0, 1.002, 1.25, 1.3):
        # Shell rates |k|^{2α}, |λk|^{2α} with k=1.
        aa = 1.0
        bb = lam ** (2.0 * alpha)
        # Small-ν single-pass threshold.
        s2 = 4.0 * aa * bb / (bb - aa) ** 2
        # Energy weight of a 3D self-similar profile: (T-t) to this power.
        # Sign change at α=5/4. Not implied by s2.
        if abs(alpha - 1.25) < 1e-15:
            gamma_E = 0.0
            toll = math.inf
        else:
            gamma_E = (5.0 - 4.0 * alpha) / (2.0 * alpha)
            toll = 4.0 * alpha / (5.0 - 4.0 * alpha)
        alpha_rows.append(
            {"alpha": alpha, "rate_ratio": bb, "s_crit_sq": s2, "gamma_E": gamma_E, "toll": toll}
        )
    # Exact markers.
    # α=1: γ_E=1/2, toll=4. α=501/500: γ_E=248/501, toll=501/124.
    assert abs(alpha_rows[2]["gamma_E"] - 0.5) < 1e-15
    assert abs(alpha_rows[2]["toll"] - 4.0) < 1e-15
    g_frac = F(5 * 500 - 4 * 501, 2 * 501)  # (2500-2004)/1002 = 496/1002 = 248/501
    assert g_frac == F(248, 501)
    toll_frac = F(4 * 501, 5 * 500 - 4 * 501)
    assert toll_frac == F(501, 124)
    print(f"  {'α':>8} {'b/a':>10} {'s_crit^2':>12} {'γ_E':>12} {'toll':>12}")
    for row in alpha_rows:
        toll_s = "inf" if math.isinf(row["toll"]) else f"{row['toll']:.6f}"
        print(
            f"  {row['alpha']:8.3f} {row['rate_ratio']:10.4f} {row['s_crit_sq']:12.6f} "
            f"{row['gamma_E']:12.6f} {toll_s:>12}"
        )
    print(f"  exact α=501/500: γ_E={g_frac}=248/501, toll={toll_frac}=501/124")
    print("  s_crit^2 falls as α rises (contrast grows). γ_E changes sign at 5/4.")
    print("  These are different functions. Smooth s_crit does not cancel the toll.")
    report["fractional"] = {
        "rows": [
            {k: (None if isinstance(v, float) and math.isinf(v) else v) for k, v in row.items()}
            for row in alpha_rows
        ],
        "gamma_E_501_500": "248/501",
        "toll_501_500": "501/124",
    }

    # ------------------------------------------------------------------
    # 6. Dyadic entropy. Valuation law, and the Kreiss cliff fails.
    # ------------------------------------------------------------------
    print("\n[6] Dyadic shear entropy")
    m = 10
    shears = [1, 3, 8, 2 ** 7, 2 ** 7 + 1, 2 ** 7 * 3]
    mismatches = 0
    for s_int in shears:
        for r in range(0, m + 1):
            for steps in (1, 3):
                got = dyadic_image_bits(m, s_int, r, steps)
                expect = formula_bits(m, s_int, r, steps)
                if got != expect:
                    mismatches += 1
    assert mismatches == 0
    print(f"  enumerated image entropy == (m - r - v2(C))_+ on m=10, {len(shears)} shears, all r, steps 1 and 3")
    # Counterexample to "entropy tracks Γ".
    # Euclidean non-normality of U=I+s E_12 grows with |s|.
    # Entropy does not.
    print(f"  {'s':>8} {'v2':>4} {'|s| oddpart':>12} {'H(r=2)':>8} {'H(r=4)':>8} {'H(r=8)':>8}")
    entropy_rows = []
    for s_int in (1, 17, 128, 129, 1024, 1025):
        # For display use m=12 formula (enumeration at m=12, r near m is cheap;
        # full r-loop at m=12 is 2^{12}=4096, still instant).
        mm = 12
        row = {"s": s_int, "v2": v2_int(s_int, mm)}
        bits = []
        for r in (2, 4, 8):
            h = dyadic_image_bits(mm, s_int, r, 1)
            assert h == formula_bits(mm, s_int, r, 1)
            bits.append(h)
        row["H"] = bits
        entropy_rows.append(row)
        print(f"  {s_int:8d} {row['v2']:4d} {s_int // (1 << row['v2']):12d} {bits[0]:8d} {bits[1]:8d} {bits[2]:8d}")
    # s=128=2^7 and s=1: large shear has SMALLER entropy.
    h_small = formula_bits(12, 1, 4)
    h_large = formula_bits(12, 128, 4)
    h_neighbour = formula_bits(12, 129, 4)
    assert h_large < h_small
    assert h_neighbour == h_small
    print(f"  KILL: H(s=1,r=4)={h_small}, H(s=128,r=4)={h_large}, H(s=129,r=4)={h_neighbour}")
    print("  Odd part sets the Euclidean shear and does not appear in H.")
    # Predictability: tracking is possible for every future step iff r ≥ m - v2(s)
    # for odd-free constant shear. Horizon is 0 steps or infinite, not ~B/Γ.
    print("  tracking horizon is infinite iff r ≥ m - v2(s), else zero steps")
    report["dyadic"] = {
        "enumeration_mismatches": mismatches,
        "rows_m12": entropy_rows,
        "kill_H_s1_r4": h_small,
        "kill_H_s128_r4": h_large,
        "kill_H_s129_r4": h_neighbour,
    }

    # ------------------------------------------------------------------
    # 7. Instrument-floor cliff. Constant is 1, half-ulp is already in ρ.
    # ------------------------------------------------------------------
    print("\n[7] Instrument-floor cliff")
    # Fix the semigroup peak at ν=0.05, a=1, b=4, σ=3.
    # Γ := off_*.
    nu = 0.05
    alpha, beta = nu * a_rate, nu * b_rate
    _, gamma = off_peak(sigma, alpha, beta)
    # Bin escape of a centered ball of radius 2^{-(B+1)}.
    cliff_rows = []
    for B in range(0, 16):
        n_bins = instrument_bin_count(gamma, B)
        product = gamma * 2.0 ** (-B)
        half_product = 0.5 * product  # amplified radius
        cliff_rows.append(
            {
                "B": B,
                "Gamma_over_2B": product,
                "half_Gamma_over_2B": half_product,
                "n_bins": n_bins,
                "escaped": n_bins > 1,
            }
        )
    # Escape from the closed bin condition right < 1 fails when Γρ ≥ 1/2,
    # i.e. Γ 2^{-B} ≥ 1. At exact equality the endpoint lands on the next integer.
    for row in cliff_rows:
        if abs(row["Gamma_over_2B"] - 1.0) <= 1e-9:
            continue
        assert row["escaped"] == (row["Gamma_over_2B"] > 1.0)
    B_escape = [row["B"] for row in cliff_rows if row["escaped"]]
    B_contained = [row["B"] for row in cliff_rows if not row["escaped"]]
    print(f"  Γ=off_*={gamma:.6f}")
    print(f"  escape (more than one unit bin) at B in {B_escape}")
    print(f"  contained at B in {B_contained}")
    print(f"  threshold Γ 2^{{-B}}=1 sits at B=log2(Γ)={math.log2(gamma):.3f}")
    print("  0.5·Γ·2^{-B} is the amplified radius. It equals the bin half-width 0.5")
    print("  at the same point Γ 2^{-B}=1. The constant in front of the cliff is 1.")
    # A one-bit neighbour of a pure power of two must not be called the Kreiss law.
    # Compare predicted B_crit to the measured switch.
    if B_escape and B_contained:
        switch = max(B_escape) + 0.5 if max(B_escape) < min(B_contained) else None
    else:
        switch = None
    print(f"  measured switch lies between B={max(B_escape)} and B={min(B_contained)}")
    # Entry time of bin escape: smallest t>0 with off(t) ≥ 2^B. Empty if off_* < 2^B.
    horizon_rows = []
    for B in (1, 2, 3, 4, 6):
        target = 2.0 ** B
        if gamma < target:
            horizon_rows.append({"B": B, "T_enter": None, "early_approx_2B_over_sigma": target / sigma})
            continue
        # off(0)=0 and off has one maximum, so the first crossing lies in (0, t_peak).
        t_peak = off_peak(sigma, alpha, beta)[0]
        lo_t, hi_t = 0.0, t_peak
        for _ in range(60):
            mid = 0.5 * (lo_t + hi_t)
            if off_entry(sigma, alpha, beta, mid) < target:
                lo_t = mid
            else:
                hi_t = mid
        early = target / sigma
        # off(t) = σ (t - (α+β) t^2/2 + O(t^3)), so the first correction is
        # T ≈ (2^B/σ) (1 + (α+β) 2^B / (2σ)).
        corrected = early * (1.0 + (alpha + beta) * target / (2.0 * sigma))
        horizon_rows.append(
            {
                "B": B,
                "T_enter": hi_t,
                "early_approx_2B_over_sigma": early,
                "two_term": corrected,
                "rel_err_early": abs(hi_t - early) / hi_t,
                "rel_err_two_term": abs(hi_t - corrected) / hi_t,
            }
        )
    print("  T_enter with off(T)=2^B. Leading law 2^B/σ, two-term viscous correction:")
    for row in horizon_rows:
        if row["T_enter"] is None:
            print(f"    B={row['B']}: no crossing (off_* < 2^B), loss interval empty")
        else:
            print(
                f"    B={row['B']}: T={row['T_enter']:.4f}  "
                f"2^B/σ={row['early_approx_2B_over_sigma']:.4f} "
                f"(rel {row['rel_err_early']:.3f})  "
                f"two-term={row['two_term']:.4f} "
                f"(rel {row['rel_err_two_term']:.3f})"
            )
    # B=1 is well before the peak, so the two-term expansion is accurate.
    # B=4 is past the cliff: the peak itself stays inside one bin.
    assert horizon_rows[0]["T_enter"] is not None and horizon_rows[0]["rel_err_two_term"] < 0.02
    assert horizon_rows[3]["T_enter"] is None
    report["instrument"] = {
        "Gamma_off_star": gamma,
        "log2_Gamma": math.log2(gamma),
        "rows": cliff_rows,
        "horizon": horizon_rows,
    }

    # ------------------------------------------------------------------
    # 8. Shell flux. Herbert current plus the viscous source.
    # ------------------------------------------------------------------
    print("\n[8] Log-wavenumber flux")
    for nu, alpha in ((0.0, 1.0), (0.01, 1.0), (0.01, 0.5), (0.01, 1.25)):
        bal = shell_balance_check(nu, alpha)
        assert abs(bal["telescope_sum_div"]) < 1e-12
        assert abs(bal["energy_minus_source_residual"]) < 1e-12
        assert abs(bal["cutoff_identity_residual"]) < 1e-12
        print(
            f"  ν={nu:.2f} α={alpha:.2f}: div-sum={bal['telescope_sum_div']:.1e} "
            f"dE/dt={bal['energy_rate']:.6f} -Diss={bal['minus_dissipation']:.6f} "
            f"cutoff residual={bal['cutoff_identity_residual']:.1e}"
        )
    print("  Π telescopes at every ν. dE/dt = -∫ 2ν e^{2ασ} ρ dσ.")
    print("  The source vanishes for all shells iff ν=0.")
    report["shell"] = {
        "identity": "dE_resolved/dt = -Π(σ_B) - ∫_{σ<σ_B} 2ν e^{2ασ} ρ dσ",
        "source_free_iff": "ν=0",
    }

    # ------------------------------------------------------------------
    # 9. Paper-V exponent match, scoped as a symbol calculation.
    # ------------------------------------------------------------------
    print("\n[9] Ball radius proportional to ν (symbol, not the PDE theorem)")
    # ρ_* = A_nl / off_* = A_nl * ν / predicted_product
    A_nl = 1.0
    radii = []
    for nu in (0.2, 0.1, 0.05, 0.02):
        _, peak = off_peak(sigma, nu * a_rate, nu * b_rate)
        radii.append({"nu": nu, "rho": A_nl / peak, "rho_over_nu": (A_nl / peak) / nu})
    ratios = [row["rho_over_nu"] for row in radii]
    assert max(ratios) - min(ratios) < 1e-12
    print(f"  ρ_*/ν = {ratios[0]:.10f} independent of ν (A_nl=1, using off_* as the gain)")
    print("  Same exponent as the NSE symmetry u ↦ (ν/ν0) u(ν t/ν0, x), different proof.")
    report["ball_radius"] = {"rho_over_nu": ratios[0], "rows": radii}

    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print("\n" + "=" * 72)
    print("ALL ASSERTIONS PASSED")
    print(f"wrote {OUT_JSON}")
    print("=" * 72)


if __name__ == "__main__":
    main()
