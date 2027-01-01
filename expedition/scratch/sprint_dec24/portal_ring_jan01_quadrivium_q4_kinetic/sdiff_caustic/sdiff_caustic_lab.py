#!/usr/bin/env python3
"""Kinetic Tupu / Arnold SDiff desingularization lab.

Phase-1 discovery only. Reproduces the static Takebe N=64 Tupu baseline,
then stress-tests moving cusps, inviscid Burgers pre-shock, and algebraic
compactification of a Buckmaster-type profile. Prints a receipt and writes
results.json next to this file.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np

OUT = Path(__file__).resolve().parent
PI = math.pi


def romberg(vals):
    """Takebe 4^k Richardson table. vals[i] is trapezoid at h, h/2, ..."""
    T = [[v] for v in vals]
    for k in range(1, len(vals)):
        for i in range(k, len(vals)):
            T[i].append((4**k * T[i][k - 1] - T[i - 1][k - 1]) / (4**k - 1))
    return T


def trap_panels(f, a, b, N):
    """Composite trapezoid, N panels. f may be vectorized."""
    h = (b - a) / N
    xs = a + h * np.arange(N + 1)
    ys = np.asarray(f(xs), dtype=float)
    ys[0] *= 0.5
    ys[-1] *= 0.5
    return float(h * np.sum(ys))


def takebe_corner(f, a, b, Ns=(4, 8, 16, 32, 64)):
    traps = [trap_panels(f, a, b, N) for N in Ns]
    table = romberg(traps)
    return traps, table[-1][-1], [table[-1][k] for k in range(len(Ns))]


# ---------------------------------------------------------------------------
# Chebyshev Lobatto (DCT-I), numpy.chebval convention: p = sum c_k T_k
# ---------------------------------------------------------------------------

def lobatto(N):
    return np.cos(np.pi * np.arange(N + 1) / N)


def cheb_coeffs(y):
    N = y.size - 1
    ext = np.concatenate([y, y[-2:0:-1]])
    spec = np.fft.rfft(ext).real
    c = spec[: N + 1] / N
    c[0] *= 0.5
    c[-1] *= 0.5
    return c


def cheb_eval(c, z):
    return np.polynomial.chebyshev.chebval(z, c)


def pullback_error(f_of_z, N, n_test=4000, z_extra=None):
    """Interpolate f on Lobatto nodes in z in [-1, 1]. Return Linf, tail, coeffs."""
    z = lobatto(N)
    y = np.asarray(f_of_z(z), dtype=float)
    c = cheb_coeffs(y)
    zt = np.linspace(-1.0, 1.0, n_test)
    if z_extra is not None:
        zt = np.concatenate([zt, np.asarray(z_extra, dtype=float)])
    err = float(np.max(np.abs(cheb_eval(c, zt) - f_of_z(zt))))
    e = c * c
    tot = float(np.sum(e)) + 1e-300
    tail = float(np.sum(e[N // 2 :]) / tot)
    return err, tail, c


def clenshaw_curtis(f, N):
    """∫_{-1}^{1} f via interpolatory Chebyshev-Lobatto (Clenshaw–Curtis)."""
    c = cheb_coeffs(np.asarray(f(lobatto(N)), dtype=float))
    s = 2.0 * c[0]
    for k in range(2, c.size, 2):
        s += c[k] * (2.0 / (1.0 - k * k))
    return float(s)


def dx_min_of(x):
    xs = np.sort(np.asarray(x, dtype=float))
    d = np.diff(xs)
    d = d[d > 0]
    return float(np.min(d)) if d.size else float("nan")


def tail_rate(c):
    """Estimated |c_k| ~ exp(-sigma k). sigma from modes N/4 and N/2."""
    N = c.size - 1
    k1 = max(2, N // 4)
    k2 = max(k1 + 1, N // 2)
    a = abs(c[k1]) + 1e-300
    b = abs(c[k2]) + 1e-300
    return float(np.log(a / b) / (k2 - k1))


# ---------------------------------------------------------------------------
# Maps
# ---------------------------------------------------------------------------

def affine_from_z(z, a, b):
    return 0.5 * (a + b) + 0.5 * (b - a) * z


def arcsinh_map(z, a, b, xs, eps):
    """z in [-1, 1] -> x. RN cumulative of ((x-xs)^2+eps^2)^{-1/2}."""
    alpha = np.arcsinh((a - xs) / eps)
    beta = np.arcsinh((b - xs) / eps)
    u = 0.5 * (alpha + beta) + 0.5 * (beta - alpha) * z
    x = xs + eps * np.sinh(u)
    # dx/dz
    xp = eps * np.cosh(u) * 0.5 * (beta - alpha)
    return x, xp, float(beta - alpha)


def split_quadratic_panels(a, b, xs):
    """Return (x_of_z, span) for left and right quadratic charts.
    z=-1 is the caustic, z=+1 is the outer endpoint. x = xs ± s^2.
    """
    left = xs - a
    right = b - xs

    def left_x(z):
        s = np.sqrt(left) * (z + 1.0) * 0.5
        return xs - s * s

    def right_x(z):
        s = np.sqrt(right) * (z + 1.0) * 0.5
        return xs + s * s

    return left_x, right_x


def split_linear_panels(a, b, xs):
    def left_x(z):
        return affine_from_z(z, a, xs)

    def right_x(z):
        return affine_from_z(z, xs, b)

    return left_x, right_x


def split_cubic_panels(a, b, xs):
    """x = xs ± S * s^3, s=(z+1)/2 in [0,1]. Fold chart, still critical at xs."""
    left = xs - a
    right = b - xs

    def left_x(z):
        s = (z + 1.0) * 0.5
        return xs - left * s**3

    def right_x(z):
        s = (z + 1.0) * 0.5
        return xs + right * s**3

    return left_x, right_x


def panel_pair_error(f, maps, n_per, z_extra=None):
    """Max Linf / worst tail over two panels. n_per = degree per panel."""
    errs, tails, dxs, sigmas = [], [], [], []
    for mp in maps:
        def foz(z, mp=mp):
            return f(mp(z))

        err, tail, c = pullback_error(foz, n_per, z_extra=z_extra)
        errs.append(err)
        tails.append(tail)
        sigmas.append(tail_rate(c))
        z = lobatto(n_per)
        dxs.append(dx_min_of(mp(z)))
    return {
        "linf": float(max(errs)),
        "tail": float(max(tails)),
        "dx_min": float(min(dxs)),
        "sigma": float(min(sigmas)),
        "nodes": int(2 * (n_per + 1)),
    }


# ---------------------------------------------------------------------------
# (0) Static baseline — byte-level match of the LPI-501 trapezoid
# ---------------------------------------------------------------------------

def static_baseline():
    pi4 = PI / 4.0

    def trap_unif(N):
        h = 1.0 / N
        return h * (0.5 + sum(math.sqrt(max(0.0, 1.0 - (k * h) ** 2)) for k in range(1, N)))

    def trap_tupu(N):
        h = 1.0 / N
        def fv(u):
            return 2.0 * u * u * math.sqrt(2.0 - u * u)
        return h * (0.5 * (fv(0.0) + fv(1.0)) + sum(fv(k * h) for k in range(1, N)))

    Ns = [4, 8, 16, 32, 64]
    Tu = romberg([trap_unif(N) for N in Ns])
    Tt = romberg([trap_tupu(N) for N in Ns])
    eu = abs(Tu[-1][-1] - pi4)
    et = abs(Tt[-1][-1] - pi4)
    return {
        "pi4": pi4,
        "uniform_corner": Tu[-1][-1],
        "tupu_corner": Tt[-1][-1],
        "uniform_err": eu,
        "tupu_err": et,
        "speedup": eu / et,
        "uniform_row": [abs(v - pi4) for v in Tu[-1]],
        "tupu_row": [abs(v - pi4) for v in Tt[-1]],
    }


# ---------------------------------------------------------------------------
# (a) Moving cusp
# ---------------------------------------------------------------------------

def cusp(x, xs, eps):
    d = x - xs
    return np.sqrt(d * d + eps * eps)


def cusp_integral(a, b, xs, eps):
    def ant(x):
        z = x - xs
        s = np.sqrt(z * z + eps * eps)
        return 0.5 * z * s + 0.5 * eps * eps * np.log(z + s)
    return float(ant(b) - ant(a))


def sqrt_abs(x, xs):
    return np.sqrt(np.abs(x - xs))


def kink_abs(x, xs):
    return np.abs(x - xs)


def experiment_a():
    a, b = -1.0, 1.0
    out = {"quadrature": [], "spectral": [], "tracking": [], "branch": []}

    # --- Takebe quadrature of ∫ sqrt((x-xs)^2+eps^2) dx ---
    for eps in (1e-1, 1e-2, 1e-3, 1e-4, 1e-6):
        for xs in (0.0, 0.6):
            exact = cusp_integral(a, b, xs, eps)
            # uniform
            _, u_corner, _ = takebe_corner(lambda x, xs=xs, eps=eps: cusp(x, xs, eps), a, b)
            # static endpoint Tupu: cluster at x=+1 via x = 1 - 2 s^2? Original grade
            # on [-1,1] is NOT the [0,1] chart. Use the global quadratic that
            # fixes the endpoint x=1: x = 1 - s^2, s from 0 to sqrt(2),
            # integrand cusp(1-s^2) * 2 s, integrated s in [0, sqrt(2)].
            S = math.sqrt(2.0)

            def static_integrand(s, xs=xs, eps=eps):
                x = 1.0 - s * s
                return cusp(x, xs, eps) * (2.0 * s)

            _, s_corner, _ = takebe_corner(static_integrand, 0.0, S)
            # dynamic piecewise quadratic, N/2 panels per side (fair total N)
            def dyn_quad_trap(N, xs=xs, eps=eps):
                nL = max(2, N // 2)
                nR = N - nL
                def left(u):
                    # u in [0, sqrt(xs-a)], x = xs - u^2
                    return cusp(xs - u * u, xs, eps) * (2.0 * u)
                def right(u):
                    return cusp(xs + u * u, xs, eps) * (2.0 * u)
                SL = math.sqrt(xs - a)
                SR = math.sqrt(b - xs)
                return trap_panels(left, 0.0, SL, nL) + trap_panels(right, 0.0, SR, nR)

            Ns = [4, 8, 16, 32, 64]
            dyn_traps = [dyn_quad_trap(N) for N in Ns]
            dyn_corner = romberg(dyn_traps)[-1][-1]

            # arcsinh RN diffeomorphism, uniform panels in the cumulative coordinate
            alpha = math.asinh((a - xs) / eps)
            beta = math.asinh((b - xs) / eps)

            def ar_integrand(z, xs=xs, eps=eps, alpha=alpha, beta=beta):
                # z in [0,1]
                u = alpha + (beta - alpha) * z
                # f * dx/dz = (eps cosh u) * (eps (beta-alpha) cosh u)
                return (eps * eps) * (beta - alpha) * (np.cosh(u) ** 2)

            _, ar_corner, _ = takebe_corner(ar_integrand, 0.0, 1.0)
            out["quadrature"].append({
                "eps": eps,
                "xs": xs,
                "exact": exact,
                "uniform_err": abs(u_corner - exact),
                "static_endpoint_err": abs(s_corner - exact),
                "dynamic_quad_err": abs(dyn_corner - exact),
                "arcsinh_err": abs(ar_corner - exact),
            })

    # --- spectral Linf of the pullback, nodes matched ---
    for eps in (1e-1, 1e-2, 1e-3, 1e-4, 1e-6, 0.0):
        xs = 0.25
        for N in (16, 32, 64, 128):
            if eps == 0.0:
                f = lambda x, xs=xs: kink_abs(x, xs)
            else:
                f = lambda x, xs=xs, eps=eps: cusp(x, xs, eps)

            def f_aff(z, f=f):
                return f(affine_from_z(z, a, b))

            e_u, t_u, c_u = pullback_error(f_aff, N)
            z_nodes = lobatto(N)
            dx_u = dx_min_of(affine_from_z(z_nodes, a, b))

            n_per = N // 2
            q_maps = split_quadratic_panels(a, b, xs)
            lin_maps = split_linear_panels(a, b, xs)
            cub_maps = split_cubic_panels(a, b, xs)
            q = panel_pair_error(f, q_maps, n_per)
            lin = panel_pair_error(f, lin_maps, n_per)
            cub = panel_pair_error(f, cub_maps, n_per)

            if eps > 0.0:
                def f_ar(z, f=f, xs=xs, eps=eps):
                    x, xp, _ = arcsinh_map(z, a, b, xs, eps)
                    return f(x)

                e_ar, t_ar, c_ar = pullback_error(f_ar, N)
                xz, xp, span = arcsinh_map(z_nodes, a, b, xs, eps)
                dx_ar = dx_min_of(xz)
                kp = float(np.max(np.abs(xp)) / np.min(np.abs(xp)))
                sig_ar = tail_rate(c_ar)
            else:
                e_ar = t_ar = dx_ar = kp = sig_ar = float("nan")

            out["spectral"].append({
                "eps": eps,
                "xs": xs,
                "N": N,
                "uniform_linf": e_u,
                "uniform_tail": t_u,
                "uniform_sigma": tail_rate(c_u),
                "uniform_dx": dx_u,
                "split_linear_linf": lin["linf"],
                "split_linear_tail": lin["tail"],
                "split_linear_dx": lin["dx_min"],
                "quad_linf": q["linf"],
                "quad_tail": q["tail"],
                "quad_dx": q["dx_min"],
                "quad_sigma": q["sigma"],
                "cubic_linf": cub["linf"],
                "cubic_tail": cub["tail"],
                "cubic_dx": cub["dx_min"],
                "arcsinh_linf": e_ar,
                "arcsinh_tail": t_ar,
                "arcsinh_sigma": sig_ar,
                "arcsinh_dx": dx_ar,
                "arcsinh_kappa": kp,
            })

    # genuine interior square-root branch √|x-xs| (the moving descendant of √(1-x^2))
    xs = 0.25
    f = lambda x, xs=xs: sqrt_abs(x, xs)
    for N in (16, 32, 64, 128):
        def f_aff(z, f=f):
            return f(affine_from_z(z, a, b))
        e_u, t_u, _ = pullback_error(f_aff, N)
        n_per = N // 2
        q = panel_pair_error(f, split_quadratic_panels(a, b, xs), n_per)
        lin = panel_pair_error(f, split_linear_panels(a, b, xs), n_per)
        out["branch"].append({
            "N": N,
            "uniform_linf": e_u,
            "uniform_tail": t_u,
            "split_linear_linf": lin["linf"],
            "quad_linf": q["linf"],
            "quad_tail": q["tail"],
            "quad_dx": q["dx_min"],
        })

    # tracking lag: chart centered at xs+δ, truth centered at xs
    xs = 0.0
    eps = 1e-3
    N = 64
    n_per = N // 2
    for delta in (0.0, 1e-4, 1e-3, 1e-2, 0.1, 0.5):
        f = lambda x, xs=xs, eps=eps: cusp(x, xs, eps)
        q = panel_pair_error(f, split_quadratic_panels(a, b, xs + delta), n_per)
        if eps > 0:
            def f_ar(z, f=f, delta=delta):
                x, _, _ = arcsinh_map(z, a, b, xs + delta, eps)
                return f(x)
            e_ar, _, _ = pullback_error(f_ar, N)
        else:
            e_ar = float("nan")
        out["tracking"].append({
            "delta": delta,
            "delta_over_eps": delta / eps,
            "quad_linf": q["linf"],
            "arcsinh_linf": e_ar,
        })
    return out


# ---------------------------------------------------------------------------
# (b) Burgers
# ---------------------------------------------------------------------------

def burgers_xi(x, t, n_it=70):
    """Solve ξ - t sin ξ = x, ξ in [-π, π].

    X(ξ)=ξ-t sin ξ is strictly increasing for |t|<1 (X'≥1-|t|>0), so bisection
    cannot leave the sheet. Newton does, once X' is small and a step exceeds
    the float argument-reduction range of sin.
    """
    x = np.asarray(x, dtype=float)
    lo = np.full(x.shape, -PI)
    hi = np.full(x.shape, PI)
    for _ in range(n_it):
        mid = 0.5 * (lo + hi)
        go_hi = (mid - t * np.sin(mid)) < x
        lo = np.where(go_hi, mid, lo)
        hi = np.where(go_hi, hi, mid)
    return 0.5 * (lo + hi)


def burgers_u_of_x(x, t):
    xi = burgers_xi(x, t)
    return -np.sin(xi), xi


def experiment_b():
    a, b = -PI, PI
    tcrit = 1.0
    out = {"checks": {}, "rows": [], "limiting_fold": []}

    # Newton sanity at a steep time
    x_test = np.linspace(a, b, 2001)
    for t in (0.0, 0.5, 0.99):
        u, xi = burgers_u_of_x(x_test, t)
        res = np.max(np.abs(xi - t * np.sin(xi) - x_test))
        idres = np.max(np.abs(u + np.sin(xi)))
        out["checks"][str(t)] = {"newton_res": float(res), "identity_res": float(idres)}

    for t in (0.0, 0.5, 0.9, 0.99, 0.999):
        tau = tcrit - t
        for N in (16, 32, 64, 128, 256):
            def f(x, t=t):
                u, _ = burgers_u_of_x(np.asarray(x, dtype=float), t)
                return u

            # Lagrangian image: uniform in ξ, compressed in x, so the caustic is sampled.
            xi_s = np.linspace(a, b, 12000)
            x_s = xi_s - t * np.sin(xi_s)
            z_aff = x_s / PI

            def f_aff(z, f=f):
                return f(affine_from_z(z, a, b))

            e_u, t_u, c_u = pullback_error(f_aff, N, n_test=4000, z_extra=z_aff)
            z_nodes = lobatto(N)
            x_nodes = affine_from_z(z_nodes, a, b)
            dx_u = dx_min_of(x_nodes)

            # Fourier equispaced interpolant (periodic baseline)
            M = N
            x_eq = np.linspace(a, b, M, endpoint=False)
            y_eq = f(x_eq)
            Y = np.fft.fft(y_eq)
            power = np.abs(Y) ** 2
            # modes above |k| > M/4
            k = np.fft.fftfreq(M) * M
            tail_mask = np.abs(k) > (M / 4.0)
            four_tail = float(np.sum(power[tail_mask]) / (np.sum(power) + 1e-300))
            # resample error
            # Evaluate the trigonometric interpolant on the Lagrangian image
            # (uniform ξ), which resolves the caustic. Dirichlet kernel via DFT.
            half = M // 2
            # y_hat_k for k=-half..half-1
            # DFT mode 0 is anchored at the first sample x=a, not at x=0.
            phase = np.exp(1j * np.outer(x_s - a, np.fft.fftfreq(M, d=(b - a) / M) * 2 * PI))
            # np.fft.fftfreq(M) * M = integer modes; angular freq = mode (domain 2π)
            modes = np.fft.fftfreq(M) * M
            yhat = Y / M
            e_four = float(np.max(np.abs(np.real(phase @ yhat) - f(x_s))))
            dx_four = float((b - a) / M)

            # Lagrangian pullback is -sin(ξ), independent of t. Spectral tail of sin.
            def f_lag(z):
                xi = affine_from_z(z, a, b)
                return -np.sin(xi)

            e_lag, t_lag, c_lag = pullback_error(f_lag, N)
            # Jacobian of the characteristic map X_ξ = 1 - t cos ξ
            xi_nodes = affine_from_z(z_nodes, a, b)
            J = 1.0 - t * np.cos(xi_nodes)
            Jabs = np.abs(J)
            # physical spacing of Lagrangian markers placed at Chebyshev ξ
            Xmark = xi_nodes - t * np.sin(xi_nodes)
            dx_lag = dx_min_of(Xmark)
            kappa_lag = float(np.max(Jabs) / max(np.min(Jabs), 1e-300))

            # dynamic arcsinh Tupu with sensor width ε = τ (Jacobian scale)
            # and with geometric width τ^{3/2}
            rows_eps = {}
            for name, eps_eff in (("jac", max(tau, 1e-6)), ("geom", max(tau ** 1.5, 1e-8))):
                def f_ar(z, f=f, eps_eff=eps_eff):
                    x, _, _ = arcsinh_map(z, a, b, 0.0, eps_eff)
                    return f(x)

                alpha = np.arcsinh((a - 0.0) / eps_eff)
                beta = np.arcsinh((b - 0.0) / eps_eff)
                u_s = np.arcsinh(x_s / eps_eff)
                z_ar = (2.0 * u_s - alpha - beta) / (beta - alpha)
                e_ar, t_ar, c_ar = pullback_error(f_ar, N, n_test=2000, z_extra=z_ar)
                xz, xp, span = arcsinh_map(z_nodes, a, b, 0.0, eps_eff)
                rows_eps[name] = {
                    "linf": e_ar,
                    "tail": t_ar,
                    "sigma": tail_rate(c_ar),
                    "dx": dx_min_of(xz),
                    "kappa": float(np.max(np.abs(xp)) / np.min(np.abs(xp))),
                    "span": span,
                    "eps_eff": eps_eff,
                }

            n_per = max(4, N // 2)
            # Caustic sits at z=-1 on every split chart. Sample that end in z.
            z_end = -1.0 + (np.linspace(0.0, 1.0, 2000) ** 3) * min(1.0, 40.0 * (tau ** 0.5 + 1e-4))
            q = panel_pair_error(f, split_quadratic_panels(a, b, 0.0), n_per, z_extra=z_end)
            cub = panel_pair_error(f, split_cubic_panels(a, b, 0.0), n_per, z_extra=z_end)
            lin = panel_pair_error(f, split_linear_panels(a, b, 0.0), n_per, z_extra=z_end)

            # computational advection speed for a comoving arcsinh chart that is
            # NOT the characteristic foliation. Profile is NOT frozen.
            # v_ξ = (u - Φ_t) / Φ_ξ. Shock stays at 0 so a fixed-shape map has Φ_t=0
            # if eps_eff is frozen; with eps_eff(t)=τ the shape breathes.
            # Measure both.
            eps_eff = max(tau, 1e-6)
            z_m = lobatto(N)
            x_m, xp_m, _ = arcsinh_map(z_m, a, b, 0.0, eps_eff)
            u_m, _ = burgers_u_of_x(x_m, t)
            # Φ_t = 0 for a frozen width centered at the stationary shock
            v_xi = u_m / xp_m
            v_max = float(np.max(np.abs(v_xi)))
            # Chebyshev CFL: Δξ_min ~ spacing of lobatto
            dz = dx_min_of(z_m)
            dt_tupu = 0.5 * dz / max(v_max, 1e-300)
            # uniform Eulerian CFL on the same nodes
            u_nodes, _ = burgers_u_of_x(x_nodes, t)
            # spectral CFL uses Δx_min
            dt_unif = 0.5 * dx_u / max(float(np.max(np.abs(u_nodes))), 1e-300)
            # Lagrangian computational velocity is identically 0
            dt_lag = float("inf")

            out["rows"].append({
                "t": t,
                "tau": tau,
                "N": N,
                "cheb_linf": e_u,
                "cheb_tail": t_u,
                "cheb_sigma": tail_rate(c_u),
                "cheb_dx": dx_u,
                "fourier_linf": e_four,
                "fourier_tail": four_tail,
                "fourier_dx": dx_four,
                "lag_linf": e_lag,
                "lag_tail": t_lag,
                "lag_dx": dx_lag,
                "lag_kappa": kappa_lag,
                "Jmin": float(np.min(Jabs)),
                "quad_linf": q["linf"],
                "quad_tail": q["tail"],
                "quad_dx": q["dx_min"],
                "cubic_linf": cub["linf"],
                "cubic_tail": cub["tail"],
                "cubic_dx": cub["dx_min"],
                "split_linf": lin["linf"],
                "ar_jac_linf": rows_eps["jac"]["linf"],
                "ar_jac_tail": rows_eps["jac"]["tail"],
                "ar_jac_dx": rows_eps["jac"]["dx"],
                "ar_jac_kappa": rows_eps["jac"]["kappa"],
                "ar_geom_linf": rows_eps["geom"]["linf"],
                "ar_geom_tail": rows_eps["geom"]["tail"],
                "ar_geom_dx": rows_eps["geom"]["dx"],
                "ar_geom_kappa": rows_eps["geom"]["kappa"],
                "vxi_max_frozen_arcsinh": v_max,
                "dt_tupu": dt_tupu,
                "dt_unif": dt_unif,
                "dt_lag": dt_lag,
            })

    # Limiting fold profile u = -sgn(x) |x|^{1/3} on [-π, π], the t=t_crit normal form
    def fold(x):
        return -np.sign(x) * np.abs(x) ** (1.0 / 3.0)

    for N in (32, 64, 128, 256):
        def f_aff(z):
            return fold(affine_from_z(z, a, b))
        e_u, t_u, _ = pullback_error(f_aff, N, n_test=8000)
        n_per = N // 2
        q = panel_pair_error(fold, split_quadratic_panels(a, b, 0.0), n_per)
        cub = panel_pair_error(fold, split_cubic_panels(a, b, 0.0), n_per)
        # pure cubic coordinate on the whole interval: x = π z^3, single chart (not split)
        def f_cub_global(z):
            return fold(PI * z**3)
        e_c, t_c, c_c = pullback_error(f_cub_global, N, n_test=8000)
        out["limiting_fold"].append({
            "N": N,
            "cheb_linf": e_u,
            "cheb_tail": t_u,
            "quad_split_linf": q["linf"],
            "quad_split_tail": q["tail"],
            "cubic_split_linf": cub["linf"],
            "cubic_global_linf": e_c,
            "cubic_global_tail": t_c,
            "cubic_global_sigma": tail_rate(c_c),
            "cubic_global_dx": dx_min_of(PI * lobatto(N) ** 3),
        })
    return out


# ---------------------------------------------------------------------------
# (c) Buckmaster-type algebraic profile on R
# ---------------------------------------------------------------------------

def experiment_c():
    """U = (1+ξ^2)^{-α/2}.
    tan compactification: ξ=tan(π ζ/2), U=cos(π ζ/2)^α on ζ in (-1,1).
    Tupu quadratic: ξ = u/sqrt(1-u^2), U=(1-u^2)^{α/2}.
    Truncation: ξ=L ζ.
    """
    out = []
    for alpha in (0.5, 1.0, 1.5, 2.0):
        for N in (16, 32, 64, 128):
            # Chebyshev zeros (strictly inside) so tan/tupu poles are not sampled
            k = np.arange(N + 1)
            zeta = np.cos(np.pi * (k + 0.5) / (N + 1))

            def fit_err(y, zeta=zeta):
                c = np.polynomial.chebyshev.chebfit(zeta, y, N)
                # test on a denser zero set
                kd = np.arange(8 * (N + 1))
                zd = np.cos(np.pi * (kd + 0.5) / kd.size)
                pred = np.polynomial.chebyshev.chebval(zd, c)
                return c, pred, zd

            # tan
            y_tan = np.cos(np.pi * zeta / 2.0) ** alpha
            c, _, _ = fit_err(y_tan)
            kd = np.arange(8 * (N + 1))
            zd = np.cos(np.pi * (kd + 0.5) / kd.size)
            y_tan_d = np.cos(np.pi * zd / 2.0) ** alpha
            e_tan = float(np.max(np.abs(np.polynomial.chebyshev.chebval(zd, c) - y_tan_d)))
            ecoef = c * c
            tail_tan = float(np.sum(ecoef[N // 2 :]) / (np.sum(ecoef) + 1e-300))

            # Tupu quadratic compactification
            y_tu = (1.0 - zeta * zeta) ** (alpha / 2.0)
            c2 = np.polynomial.chebyshev.chebfit(zeta, y_tu, N)
            y_tu_d = (1.0 - zd * zd) ** (alpha / 2.0)
            e_tu = float(np.max(np.abs(np.polynomial.chebyshev.chebval(zd, c2) - y_tu_d)))
            e2 = c2 * c2
            tail_tu = float(np.sum(e2[N // 2 :]) / (np.sum(e2) + 1e-300))

            # truncations
            trunc = {}
            for L in (10.0, 100.0, 1000.0):
                def U(z, L=L, alpha=alpha):
                    xi = L * z
                    return (1.0 + xi * xi) ** (-alpha / 2.0)
                # Lobatto includes endpoints; fine for truncation
                e_L, t_L, c_L = pullback_error(U, N)
                # tail mass of the TRUE profile outside [-L, L], relative L2 weight
                # ∫_{L}^{∞} (1+ξ^2)^{-α} dξ roughly ~ ∫_L^∞ ξ^{-α} dξ
                if alpha > 1.0:
                    tail_mass = (L ** (1.0 - alpha)) / (alpha - 1.0)
                    # compare to full ∫_0^∞ (1+ξ^2)^{-α/2} which we estimate crudely by the
                    # value at the truncation: report algebraic endpoint size U(L)
                else:
                    tail_mass = float("inf")
                trunc[str(L)] = {
                    "linf_on_window": e_L,
                    "tail": t_L,
                    "sigma": tail_rate(c_L),
                    "U_at_L": float((1.0 + L * L) ** (-alpha / 2.0)),
                    "tail_mass_proxy": tail_mass,
                }

            out.append({
                "alpha": alpha,
                "N": N,
                "tan_linf": e_tan,
                "tan_tail": tail_tan,
                "tan_sigma": tail_rate(c),
                "tupu_linf": e_tu,
                "tupu_tail": tail_tu,
                "tupu_sigma": tail_rate(c2),
                "trunc": trunc,
            })
    return out


# ---------------------------------------------------------------------------
# SOP-27: cost to a fixed tolerance, advective and diffusive
# ---------------------------------------------------------------------------

def experiment_cost():
    """Snapshot Linf vs N already lives in experiment_a. Here: smallest N
    hitting tolerances, with advective cost N log2(N) / dx_min and diffusive
    cost N log2(N) / dx_min^2. Also the SDiff lift.
    """
    a, b = -1.0, 1.0
    xs = 0.0
    tols = (1e-4, 1e-6, 1e-8)
    Ns = [8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256]
    rows = []
    for eps in (1e-1, 1e-2, 1e-3, 1e-4, 1e-6):
        f = lambda x, eps=eps, xs=xs: cusp(x, xs, eps)
        for tol in tols:
            rec = {"eps": eps, "tol": tol}
            # uniform
            hit = None
            for N in Ns:
                def f_aff(z, f=f):
                    return f(affine_from_z(z, a, b))
                e, _, _ = pullback_error(f_aff, N)
                dx = dx_min_of(affine_from_z(lobatto(N), a, b))
                if e < tol:
                    hit = (N, e, dx)
                    break
            rec["uniform"] = _pack_hit(hit)
            # arcsinh
            hit = None
            for N in Ns:
                def f_ar(z, f=f, eps=eps):
                    x, _, _ = arcsinh_map(z, a, b, xs, eps)
                    return f(x)
                e, _, _ = pullback_error(f_ar, N)
                xz, xp, _ = arcsinh_map(lobatto(N), a, b, xs, eps)
                dx = dx_min_of(xz)
                kap = float(np.max(np.abs(xp)) / np.min(np.abs(xp)))
                if e < tol:
                    hit = (N, e, dx, kap)
                    break
            rec["arcsinh"] = _pack_hit(hit, with_kappa=True)
            # split quadratic, total degree budget ~ N (n_per = N//2)
            hit = None
            for N in Ns:
                n_per = max(4, N // 2)
                q = panel_pair_error(f, split_quadratic_panels(a, b, xs), n_per)
                if q["linf"] < tol:
                    hit = (q["nodes"], q["linf"], q["dx_min"])
                    break
            rec["quad"] = _pack_hit(hit)
            # split linear domain decomposition
            hit = None
            for N in Ns:
                n_per = max(4, N // 2)
                q = panel_pair_error(f, split_linear_panels(a, b, xs), n_per)
                if q["linf"] < tol:
                    hit = (q["nodes"], q["linf"], q["dx_min"])
                    break
            rec["split_linear"] = _pack_hit(hit)
            rows.append(rec)
    return rows


def _pack_hit(hit, with_kappa=False):
    if hit is None:
        return {"hit": False}
    if with_kappa:
        N, e, dx, kap = hit
    else:
        N, e, dx = hit
        kap = None
    adv = N * math.log2(N) / dx
    diff = N * math.log2(N) / (dx * dx)
    d = {
        "hit": True,
        "N": int(N),
        "linf": e,
        "dx_min": dx,
        "C_adv": adv,
        "C_diff": diff,
    }
    if kap is not None:
        d["kappa"] = kap
    return d


def sdiff_lift_check():
    """Area-preserving lift of a 1D compression.
    (x, y) = (Φ(ξ), η / Φ'(ξ)). det = 1.
    CFL binds on the compressed normal spacing.
    """
    eps = 1e-3
    a, b = -1.0, 1.0
    xs = 0.0
    z = np.linspace(-0.8, 0.8, 401)
    eta = np.linspace(-1.0, 1.0, 41)
    x, xp, _ = arcsinh_map(z, a, b, xs, eps)
    # numerical ∂(X,Y)/∂(ξ,η)
    # X = x(ξ), Y = η / xp(ξ)
    # det = xp * (1/xp) = 1
    det = xp * (1.0 / xp)
    # tangential spacing vs normal spacing on a uniform (Δξ, Δη) grid
    dz = float(z[1] - z[0])
    de = float(eta[1] - eta[0])
    dX = np.abs(xp) * dz
    dY = de / np.abs(xp)
    # speeds O(1) in both directions
    dt = np.minimum(dX, dY)  # up to a CFL constant
    return {
        "det_max_err": float(np.max(np.abs(det - 1.0))),
        "eps": eps,
        "dx_normal_min": float(np.min(dX)),
        "dy_tangential_at_that_point": float(dY[np.argmin(dX)]),
        "dt_bind_min": float(np.min(dt)),
        "dt_if_unmapped": float(min(dz, de)),  # Φ'=1 reference on same computational grid
        "cfl_penalty": float(min(dz, de) / np.min(dt)),
        "identity": "Y = η / Φ'(ξ), det DΦ = Φ' * (1/Φ') = 1",
    }


def crossover(cost_rows):
    """For each tol, find eps where arcsinh advective cost exceeds uniform, if any.
    Also report the ratio C_uniform / C_arcsinh ( >1 means arcsinh wins).
    """
    summary = []
    for rec in cost_rows:
        u = rec["uniform"]
        ar = rec["arcsinh"]
        q = rec["quad"]
        row = {"eps": rec["eps"], "tol": rec["tol"]}
        if u.get("hit") and ar.get("hit"):
            row["adv_ratio_unif_over_ar"] = u["C_adv"] / ar["C_adv"]
            row["diff_ratio_unif_over_ar"] = u["C_diff"] / ar["C_diff"]
            row["N_unif"] = u["N"]
            row["N_ar"] = ar["N"]
            row["dx_unif"] = u["dx_min"]
            row["dx_ar"] = ar["dx_min"]
            row["kappa_ar"] = ar.get("kappa")
        else:
            row["adv_ratio_unif_over_ar"] = None
            row["note"] = "miss"
            row["uniform_hit"] = u.get("hit")
            row["ar_hit"] = ar.get("hit")
        if u.get("hit") and q.get("hit"):
            row["adv_ratio_unif_over_quad"] = u["C_adv"] / q["C_adv"]
            row["diff_ratio_unif_over_quad"] = u["C_diff"] / q["C_diff"]
            row["N_quad"] = q["N"]
            row["dx_quad"] = q["dx_min"]
        summary.append(row)
    return summary


def experiment_extra():
    """Clenshaw–Curtis vs Takebe, √|x| quadrature, Legendre, high-N uniform decay."""
    a, b = -1.0, 1.0
    cc_rows = []
    for eps in (1e-2, 1e-3, 1e-4, 1e-6):
        for xs in (0.0, 0.6):
            exact = cusp_integral(a, b, xs, eps)

            def f_aff(z, xs=xs, eps=eps):
                return cusp(affine_from_z(z, a, b), xs, eps)

            def f_ar(z, xs=xs, eps=eps):
                x, xp, _ = arcsinh_map(z, a, b, xs, eps)
                return cusp(x, xs, eps) * xp

            e_cc_u = abs(clenshaw_curtis(f_aff, 64) - exact)
            e_cc_ar = abs(clenshaw_curtis(f_ar, 64) - exact)
            # raw trapezoid at N=64 (before Richardson) on arcsinh chart, z in [0,1]
            alpha = math.asinh((a - xs) / eps)
            beta = math.asinh((b - xs) / eps)

            def ar_on_unit(z, eps=eps, alpha=alpha, beta=beta):
                u = alpha + (beta - alpha) * z
                return (eps * eps) * (beta - alpha) * (np.cosh(u) ** 2)

            raw_ar = abs(trap_panels(ar_on_unit, 0.0, 1.0, 64) - exact)
            _, corner_ar, _ = takebe_corner(ar_on_unit, 0.0, 1.0)
            cc_rows.append({
                "eps": eps,
                "xs": xs,
                "cc_uniform": e_cc_u,
                "cc_arcsinh": e_cc_ar,
                "trap64_arcsinh": raw_ar,
                "takebe_arcsinh": abs(corner_ar - exact),
                "lambda_span": beta - alpha,
            })

    # Interior square-root branch quadrature, the moving analogue of ∫ sqrt(1-x^2).
    # ∫_{-1}^{1} sqrt(|x|) dx = 4/3.
    exact_b = 4.0 / 3.0

    def sqrt_abs_f(x):
        return np.sqrt(np.abs(x))

    traps_u, corner_u, row_u = takebe_corner(sqrt_abs_f, -1.0, 1.0)

    def quad_branch_trap(N):
        def side(u):
            # x = u^2, sqrt(|x|)=u, dx=2u du, integrand = 2 u^2, u in [0,1], two sides
            return 2.0 * u * u
        return 2.0 * trap_panels(side, 0.0, 1.0, max(2, N // 2))

    Ns = [4, 8, 16, 32, 64]
    traps_q = [quad_branch_trap(N) for N in Ns]
    row_q = romberg(traps_q)[-1]
    branch_quad = {
        "exact": exact_b,
        "uniform_traps": traps_u,
        "uniform_row_err": [abs(v - exact_b) for v in row_u],
        "uniform_corner_err": abs(corner_u - exact_b),
        "quad_row_err": [abs(v - exact_b) for v in row_q],
        "quad_corner_err": abs(row_q[-1] - exact_b),
    }

    # Legendre on the same interior branch, global vs one-sided quadratic chart.
    def leg_err(f_of_z, N):
        z, _ = np.polynomial.legendre.leggauss(N + 1)
        y = np.asarray(f_of_z(z), dtype=float)
        c = np.polynomial.legendre.legfit(z, y, N)
        zt = np.linspace(-1.0, 1.0, 5000)
        err = float(np.max(np.abs(np.polynomial.legendre.legval(zt, c) - f_of_z(zt))))
        e = np.asarray(c, dtype=float) ** 2
        tail = float(np.sum(e[N // 2 :]) / (np.sum(e) + 1e-300))
        return err, tail

    leg = []
    for N in (16, 32, 64):
        e_u, t_u = leg_err(lambda z: np.sqrt(np.abs(affine_from_z(z, -1.0, 1.0))), N)
        # right quadratic panel of √|x| on [0,1]: x=((z+1)/2)^2, pullback = (z+1)/2
        e_q, t_q = leg_err(lambda z: (z + 1.0) / 2.0, N)
        e_k, t_k = leg_err(lambda z: np.abs(affine_from_z(z, -1.0, 1.0)), N)
        leg.append({
            "N": N,
            "branch_uniform_linf": e_u,
            "branch_uniform_tail": t_u,
            "branch_quad_panel_linf": e_q,
            "branch_quad_panel_tail": t_q,
            "kink_uniform_linf": e_k,
            "kink_uniform_tail": t_k,
        })

    # High-N uniform Chebyshev decay of the smoothed cusp. Cluster the test grid on the layer.
    decay = []
    for eps in (1e-1, 1e-2, 1e-3, 1e-4):
        for N in (32, 64, 128, 256, 512, 1024, 2048):
            if eps <= 1e-4 and N < 256:
                continue
            z_extra = np.linspace(-min(1.0, 80 * eps), min(1.0, 80 * eps), 3000)

            def f_of_z(z, eps=eps):
                return cusp(affine_from_z(z, -1.0, 1.0), 0.0, eps)

            e, tail, c = pullback_error(f_of_z, N, n_test=1500, z_extra=z_extra)
            dx = dx_min_of(affine_from_z(lobatto(N), -1.0, 1.0))
            # spacing actually seen by the layer: interior Lobatto gap near z=0
            zn = lobatto(N)
            # physical = z on [-1,1]
            interior = np.diff(np.sort(zn))
            mid = interior[len(interior) // 2]
            decay.append({
                "eps": eps,
                "N": N,
                "linf": e,
                "tail": tail,
                "sigma": tail_rate(c),
                "dx_min": dx,
                "dx_center": float(mid),
                "C_adv_dxmin": N * math.log2(N) / dx,
                "C_adv_center": N * math.log2(N) / float(mid),
            })

    # Arcsinh smallest N hitting tolerances, with BOTH dx_min and center spacing.
    ar_hits = []
    for eps in (1e-1, 1e-2, 1e-3, 1e-4, 1e-6):
        for tol in (1e-6, 1e-8, 1e-10):
            hit = None
            for N in (8, 12, 16, 24, 32, 48, 64, 96):
                def f_of_z(z, eps=eps):
                    x, _, _ = arcsinh_map(z, -1.0, 1.0, 0.0, eps)
                    return cusp(x, 0.0, eps)

                z_extra = np.linspace(-0.3, 0.3, 2000)
                e, _, _ = pullback_error(f_of_z, N, n_test=1000, z_extra=z_extra)
                if e < tol:
                    xz, xp, span = arcsinh_map(lobatto(N), -1.0, 1.0, 0.0, eps)
                    dx = dx_min_of(xz)
                    # center gap
                    order = np.argsort(xz)
                    xsrt = xz[order]
                    midgap = float(np.diff(xsrt)[len(xsrt) // 2])
                    hit = {
                        "N": N,
                        "linf": e,
                        "dx_min": dx,
                        "dx_center": midgap,
                        "kappa": float(np.max(np.abs(xp)) / np.min(np.abs(xp))),
                        "phi_min": float(np.min(np.abs(xp))),
                        "span": span,
                        "C_adv_dxmin": N * math.log2(N) / dx,
                        "C_diff_dxmin": N * math.log2(N) / (dx * dx),
                        "C_adv_center": N * math.log2(N) / midgap,
                    }
                    break
            ar_hits.append({"eps": eps, "tol": tol, "hit": hit})

    return {"cc": cc_rows, "branch_quad": branch_quad, "legendre": leg, "decay": decay, "ar_hits": ar_hits}


def main():
    # DCT self-test
    N = 16
    z = lobatto(N)
    y = np.ones_like(z)
    c = cheb_coeffs(y)
    assert abs(c[0] - 1.0) < 1e-12 and np.max(np.abs(c[1:])) < 1e-12, c
    y2 = z**2
    c2 = cheb_coeffs(y2)
    # x^2 = (T0 + T2)/2
    assert abs(c2[0] - 0.5) < 1e-12 and abs(c2[2] - 0.5) < 1e-12, c2
    assert np.max(np.abs(cheb_eval(c2, z) - y2)) < 1e-12

    base = static_baseline()
    print("STATIC", {k: base[k] for k in ("uniform_err", "tupu_err", "speedup")})
    a = experiment_a()
    print("A quadrature done", len(a["quadrature"]), "spectral", len(a["spectral"]))
    b = experiment_b()
    print("B checks", b["checks"])
    c = experiment_c()
    print("C rows", len(c))
    cost = experiment_cost()
    cross = crossover(cost)
    lift = sdiff_lift_check()
    extra = experiment_extra()
    print("SDIFF", lift)
    print("BRANCH QUAD", extra["branch_quad"]["uniform_corner_err"], extra["branch_quad"]["quad_corner_err"])

    payload = {
        "static": base,
        "a": a,
        "b_checks": b["checks"],
        "b_rows": b["rows"],
        "b_fold": b["limiting_fold"],
        "c": c,
        "cost": cost,
        "crossover": cross,
        "sdiff": lift,
        "extra": extra,
    }
    # json-friendly
    def conv(o):
        if isinstance(o, float):
            if math.isnan(o):
                return None
            if math.isinf(o):
                return "inf"
            return o
        if isinstance(o, dict):
            return {k: conv(v) for k, v in o.items()}
        if isinstance(o, list):
            return [conv(v) for v in o]
        return o

    path = OUT / "results.json"
    path.write_text(json.dumps(conv(payload), indent=2))
    print("WROTE", path)

    # compact receipt
    print("\n===== RECEIPT A QUAD =====")
    for r in a["quadrature"]:
        print(
            f"eps={r['eps']:.0e} xs={r['xs']:+.1f} "
            f"U={r['uniform_err']:.3e} S={r['static_endpoint_err']:.3e} "
            f"Q={r['dynamic_quad_err']:.3e} A={r['arcsinh_err']:.3e}"
        )
    print("\n===== RECEIPT A SPEC N=64 =====")
    for r in a["spectral"]:
        if r["N"] != 64:
            continue
        print(
            f"eps={r['eps']:.0e} U={r['uniform_linf']:.3e} Lin={r['split_linear_linf']:.3e} "
            f"Q={r['quad_linf']:.3e} Cub={r['cubic_linf']:.3e} Ar={r['arcsinh_linf']:.3e} "
            f"dxU={r['uniform_dx']:.3e} dxQ={r['quad_dx']:.3e} dxA={r['arcsinh_dx']:.3e} "
            f"kA={r['arcsinh_kappa']}"
        )
    print("\n===== RECEIPT A BRANCH =====")
    for r in a["branch"]:
        print(
            f"N={r['N']} U={r['uniform_linf']:.3e} Lin={r['split_linear_linf']:.3e} "
            f"Q={r['quad_linf']:.3e} tailQ={r['quad_tail']:.3e}"
        )
    print("\n===== RECEIPT A TRACK =====")
    for r in a["tracking"]:
        print(
            f"d/eps={r['delta_over_eps']:.3g} Q={r['quad_linf']:.3e} A={r['arcsinh_linf']:.3e}"
        )
    print("\n===== RECEIPT B N=64 =====")
    for r in b["rows"]:
        if r["N"] != 64:
            continue
        print(
            f"t={r['t']:.4f} Cheb={r['cheb_linf']:.3e} Four={r['fourier_linf']:.3e} "
            f"Lag={r['lag_linf']:.3e} Q={r['quad_linf']:.3e} Cub={r['cubic_linf']:.3e} "
            f"ArJ={r['ar_jac_linf']:.3e} ArG={r['ar_geom_linf']:.3e} "
            f"kLag={r['lag_kappa']:.3e} kAr={r['ar_jac_kappa']:.3e} "
            f"vxi={r['vxi_max_frozen_arcsinh']:.3e} dtU={r['dt_unif']:.3e} dtT={r['dt_tupu']:.3e} "
            f"tailC={r['cheb_tail']:.3e} tailF={r['fourier_tail']:.3e} tailL={r['lag_tail']:.3e}"
        )
    print("\n===== RECEIPT B FOLD =====")
    for r in b["limiting_fold"]:
        print(
            f"N={r['N']} Cheb={r['cheb_linf']:.3e} Q={r['quad_split_linf']:.3e} "
            f"CubS={r['cubic_split_linf']:.3e} CubG={r['cubic_global_linf']:.3e} "
            f"sigG={r['cubic_global_sigma']:.3f}"
        )
    print("\n===== RECEIPT C =====")
    for r in c:
        if r["N"] not in (32, 64):
            continue
        tr = r["trunc"]["100.0"]
        print(
            f"a={r['alpha']:.2f} N={r['N']} tan={r['tan_linf']:.3e} tailT={r['tan_tail']:.3e} "
            f"tupu={r['tupu_linf']:.3e} tailP={r['tupu_tail']:.3e} "
            f"L100={tr['linf_on_window']:.3e} UL={tr['U_at_L']:.3e} sigT={r['tan_sigma']:.3f}"
        )
    print("\n===== RECEIPT EXTRA CC =====")
    for r in extra["cc"]:
        print(
            f"eps={r['eps']:.0e} xs={r['xs']:+.1f} CCu={r['cc_uniform']:.3e} "
            f"CCa={r['cc_arcsinh']:.3e} trapA={r['trap64_arcsinh']:.3e} "
            f"takA={r['takebe_arcsinh']:.3e} span={r['lambda_span']:.3f}"
        )
    print("LEG", extra["legendre"])
    print("BRANCH ROW U", extra["branch_quad"]["uniform_row_err"])
    print("BRANCH ROW Q", extra["branch_quad"]["quad_row_err"])
    print("\n===== RECEIPT DECAY =====")
    for r in extra["decay"]:
        if r["N"] in (64, 256, 1024, 2048):
            print(
                f"eps={r['eps']:.0e} N={r['N']} e={r['linf']:.3e} tail={r['tail']:.3e} "
                f"sig={r['sigma']:.4f} dxC={r['dx_center']:.3e}"
            )
    print("\n===== RECEIPT AR HITS =====")
    for r in extra["ar_hits"]:
        h = r["hit"]
        if h is None:
            print(f"eps={r['eps']:.0e} tol={r['tol']:.0e} MISS")
        else:
            print(
                f"eps={r['eps']:.0e} tol={r['tol']:.0e} N={h['N']} e={h['linf']:.3e} "
                f"dx={h['dx_min']:.3e} dxC={h['dx_center']:.3e} kap={h['kappa']:.4g} "
                f"phimin={h['phi_min']:.3e} Cadv={h['C_adv_dxmin']:.4e}"
            )
    print("\n===== RECEIPT COST =====")
    for r in cross:
        print(
            f"eps={r['eps']:.0e} tol={r['tol']:.0e} "
            f"advU/A={r.get('adv_ratio_unif_over_ar')} diffU/A={r.get('diff_ratio_unif_over_ar')} "
            f"Nu={r.get('N_unif')} Na={r.get('N_ar')} "
            f"advU/Q={r.get('adv_ratio_unif_over_quad')} diffU/Q={r.get('diff_ratio_unif_over_quad')} "
            f"dxU={r.get('dx_unif')} dxA={r.get('dx_ar')} dxQ={r.get('dx_quad')} k={r.get('kappa_ar')}"
        )


if __name__ == "__main__":
    main()
