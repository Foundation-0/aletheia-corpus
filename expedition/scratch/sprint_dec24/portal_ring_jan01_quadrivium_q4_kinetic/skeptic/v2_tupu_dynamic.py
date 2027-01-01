#!/usr/bin/env python3
"""Independent Tupu quadrature audit and dynamic-singularity CFL accounting.

Reimplements the N=4..64 trapezoid + 4^k Romberg protocol from scratch and
then swaps the representation (cosine substitution, full-interval fold) and
moves the singularity. Burgers is the inviscid periodic problem
u_t + u u_x = 0, u(x,0)=-sin(x), shock at t=1.
"""

from __future__ import annotations

import math

PI = math.pi


def romberg(vals):
    T = [[v] for v in vals]
    for k in range(1, len(vals)):
        for i in range(k, len(vals)):
            T[i].append((4**k * T[i][k - 1] - T[i - 1][k - 1]) / (4**k - 1))
    return T


def trap_uniform_sqrt(N):
    h = 1.0 / N
    s = 0.5  # f(0)=1, f(1)=0
    for k in range(1, N):
        x = k * h
        s += math.sqrt(1.0 - x * x)
    return s * h


def trap_tupu(N):
    h = 1.0 / N

    def f(u):
        return 2.0 * u * u * math.sqrt(2.0 - u * u)

    s = 0.5 * (f(0.0) + f(1.0))
    for k in range(1, N):
        s += f(k * h)
    return s * h


def trap_cosine(N):
    """x = cos(theta), theta: 0 -> pi/2, integrand sin(theta)^2. Classical chart."""
    h = (PI / 2.0) / N

    def f(th):
        return math.sin(th) ** 2

    s = 0.5 * (f(0.0) + f(PI / 2.0))
    for k in range(1, N):
        s += f(k * h)
    return s * h


def trap_full_semicircle_one_sided(N):
    """int_{-1}^{1} sqrt(1-x^2) dx = pi/2 via x=1-u^2, u from 0 to sqrt(2).

    The image hits the branch point u=sqrt(2). This is the two-endpoint integral
    the one-sided Tupu chart does not desingularize.
    """
    U = math.sqrt(2.0)
    h = U / N

    def f(u):
        return 2.0 * u * u * math.sqrt(max(0.0, 2.0 - u * u))

    s = 0.5 * (f(0.0) + f(U))
    for k in range(1, N):
        s += f(k * h)
    return s * h


def cheb_coeffs(func, N):
    vals = [func(math.cos(PI * (j + 0.5) / N)) for j in range(N)]
    c = []
    for k in range(N):
        s = 0.0
        for j in range(N):
            s += vals[j] * math.cos(k * PI * (j + 0.5) / N)
        scale = (1.0 / N) if k == 0 else (2.0 / N)
        c.append(scale * s)
    return c


def trunc_proxy(c, K):
    tot = sum(v * v for v in c)
    tail = sum(v * v for v in c[K:])
    if tot <= 0.0:
        return 0.0
    return math.sqrt(tail / tot)


def newton_xi(x, t):
    z = x
    for _ in range(40):
        f = z - t * math.sin(z) - x
        fp = 1.0 - t * math.cos(z)
        if abs(fp) < 1e-14:
            break
        z -= f / fp
        if abs(f) < 1e-14:
            break
    return z


def burgers_u(x, t):
    return -math.sin(newton_xi(x, t))


def map_deriv(kind, xi, gamma, xstar):
    if kind == "id":
        return xi, 1.0
    if kind == "endpoint":
        # clusters at +1, Jacobian vanishes at xi=-1. Not a diffeomorphism.
        # xi in [-1,1], Phi = 1 - 0.5*(xi+1)**2 * (range: xi=-1 -> 1, xi=1 -> -1)
        u = 0.5 * (xi + 1.0)
        phi = 1.0 - 2.0 * u * u
        dphi = -4.0 * u * 0.5  # d(1-2u^2)/dxi, u=(xi+1)/2, du/dxi=1/2
        # phi = 1 - 2*((xi+1)/2)^2 = 1 - 0.5*(xi+1)^2
        # dphi = -(xi+1)
        return phi, -(xi + 1.0)
    if kind == "track":
        # Phi(xi)= xi + gamma*sin(pi*xi) compresses where cos(pi xi) has the
        # sign of gamma. gamma<0 compresses at xi=0. |gamma| < 1/pi.
        phi = xi + gamma * math.sin(PI * xi)
        dphi = 1.0 + gamma * PI * math.cos(PI * xi)
        # shift so the compression center sits on xstar: compose with translation
        # in a chart that fixes endpoints only when xstar==0. For xstar!=0 we
        # use a bump that fixes ±1:
        # Phi = xi + gamma * sin(pi*xi) * (1) still centered at 0.
        # Interior center c=xstar: Phi = xi + gamma*(1-xi**2)*sin( 2*atanh? )
        # Use Phi(xi) = xi + gamma * (1-xi*xi) * (xi - xstar) / (1 + (xi-xstar)**2) * const
        # Simpler explicit diffeomorphism fixing endpoints, minimum derivative near c:
        return phi, dphi
    if kind == "track_center":
        # Phi(xi)=xi + a*(xi-xstar)*exp? Keep an explicit derivative.
        # Phi(xi) = xi + gamma * math.sin(PI * xi) * math.cos(PI * xstar / 2) doesn't center it.
        # Cubic bump: delta = gamma * (1-xi**2) * math.tanh(2*(xi-xstar)) is messy.
        # Use: Phi' = 1 + gamma * cos(PI*(xi-xstar)) clipped by renormalizing
        # onto a map that fixes endpoints via integration. For the audit we
        # only need a diffeomorphism whose smallest derivative sits at xstar.
        # Construct Phi by integrating a positive speed profile.
        # speed(s) = 1 + gamma * cos(PI * (s - xstar)), |gamma|<1.
        # This does NOT fix the endpoints' images to ±1 unless the integral matches.
        # Rescale: let S(xi) = int_{-1}^{xi} speed, Phi = -1 + 2*(S-Smin)/(Smax-Smin)*? 
        # We'll compute that numerically outside for samples. Here return placeholder.
        return xi, 1.0
    raise ValueError(kind)


def integrated_center_map(xstar, gamma, ngrid=2000):
    """Diffeomorphism of [-1,1] fixing endpoints, speed = 1 + gamma cos(pi(xi-xstar)).

    |gamma|<1 guarantees speed>0. gamma<0 compresses (small speed) at xstar
    only if cos is +1 there, so pass gamma<0 to compress at xstar
    (cos(0)=1, speed=1+gamma).
    Returns sample pairs (xi, Phi, Phi') on a uniform xi grid, with Phi' the
    derivative AFTER affine renormalization onto [-1,1].
    """
    if abs(gamma) >= 1.0:
        raise ValueError("need |gamma|<1")
    xs = [-1.0 + 2.0 * i / (ngrid - 1) for i in range(ngrid)]
    speed = [1.0 + gamma * math.cos(PI * (x - xstar)) for x in xs]
    # cumulative trapezoid
    S = [0.0]
    for i in range(1, ngrid):
        dx = xs[i] - xs[i - 1]
        S.append(S[-1] + 0.5 * (speed[i] + speed[i - 1]) * dx)
    total = S[-1]
    phi = [-1.0 + 2.0 * s / total for s in S]
    # dPhi/dxi = 2 * speed / total
    dphi = [2.0 * sp / total for sp in speed]
    return xs, phi, dphi


def eval_mapped(xs, phi, dphi, f):
    return [f(p) for p in phi], dphi


def fourier_trunc_error(values, weights, kcut):
    """Relative weighted L2 error of dropping Fourier modes |k|>=kcut.

    values, weights on a uniform grid of the computational coordinate.
    weights are the pushforward factors |dPhi| so the norm is the x-norm
    when values are already the physical field sampled uniformly in xi
    (each sample represents physical width |dPhi|*dxi, and dxi is constant,
    so weight |dPhi|).
    """
    N = len(values)
    # DFT
    re = [0.0] * N
    im = [0.0] * N
    for k in range(N):
        rk = 0.0
        ik = 0.0
        kk = k if k <= N // 2 else k - N
        if abs(kk) >= kcut:
            # still need full inverse; compute all coeffs then zero
            pass
        for j in range(N):
            ang = 2.0 * PI * k * j / N
            rk += values[j] * math.cos(ang)
            ik += values[j] * math.sin(ang)
        re[k] = rk / N
        im[k] = ik / N
    for k in range(N):
        kk = k if k <= N // 2 else k - N
        if abs(kk) >= kcut:
            re[k] = 0.0
            im[k] = 0.0
    num = 0.0
    den = 0.0
    for j in range(N):
        rec = 0.0
        for k in range(N):
            ang = 2.0 * PI * k * j / N
            rec += re[k] * math.cos(ang) + im[k] * math.sin(ang)
        err = rec - values[j]
        w = weights[j]
        num += w * err * err
        den += w * values[j] * values[j]
    return math.sqrt(num / den) if den > 0 else 0.0


def stiffness(dphi, speed_of_x):
    """max |u_xi| / max|u| where u_xi = u / Phi' for a frozen-time remap
    of an advective field (Phi_t = 0). Equals max(1/|Phi'|) if |u| is the
    physical wavespeed scale and we normalize by max|u|.
    """
    inv = [abs(s) / abs(dp) for s, dp in zip(speed_of_x, dphi)]
    um = max(abs(s) for s in speed_of_x)
    return max(inv) / um if um > 0 else float("inf")


def main():
    pi4 = PI / 4.0
    pi2 = PI / 2.0
    Ns = [4, 8, 16, 32, 64]
    Tu = romberg([trap_uniform_sqrt(N) for N in Ns])
    Tt = romberg([trap_tupu(N) for N in Ns])
    Tc = romberg([trap_cosine(N) for N in Ns])
    Tf = romberg([trap_full_semicircle_one_sided(N) for N in Ns])
    print("STATIC int_0^1 sqrt(1-x^2) dx = pi/4")
    print("  uniform trap+Romberg row errs:", [f"{abs(x-pi4):.6e}" for x in Tu[-1]])
    print("  Tupu    trap+Romberg row errs:", [f"{abs(x-pi4):.6e}" for x in Tt[-1]])
    print("  cosine  trap+Romberg row errs:", [f"{abs(x-pi4):.6e}" for x in Tc[-1]])
    eu = abs(Tu[-1][-1] - pi4)
    et = abs(Tt[-1][-1] - pi4)
    ec = abs(Tc[-1][-1] - pi4)
    print(f"  final uniform {eu:.6e}")
    print(f"  final Tupu    {et:.6e}  speedup vs uniform {eu/et:.6e}")
    print(f"  final cosine  {ec:.6e}  cosine/Tupu error ratio {ec/et:.6e}")
    print(f"  claimed uniform 1.90e-4, claimed Tupu 5.38e-13, claimed ratio 3.53e8")
    print("FULL semicircle int_{-1}^{1} via one-sided x=1-u^2 onto [0, sqrt(2)]")
    print("  row errs vs pi/2:", [f"{abs(x-pi2):.6e}" for x in Tf[-1]])

    print("\nANALYTICITY: Chebyshev tail of the integrand vs the bare sqrt")
    # map [0,1] -> [-1,1] by u=(x+1)/2 so Chebyshev lives on [-1,1]
    def on_unit(f):
        def g(x):
            u = 0.5 * (x + 1.0)
            return f(u)
        return g

    c_bare = cheb_coeffs(on_unit(lambda u: math.sqrt(max(0.0, 1.0 - (1.0 - u * u) ** 2))), 64)
    c_weight = cheb_coeffs(on_unit(lambda u: 2.0 * u * u * math.sqrt(2.0 - u * u)), 64)
    c_raw = cheb_coeffs(lambda x: math.sqrt(max(0.0, 1.0 - x * x)) if abs(x) <= 1 else 0.0, 64)
    # raw on [-1,1] is the full semicircle; also the one-sided function on [0,1] pushed to [-1,1]
    def raw_half(x):
        # x in [-1,1] corresponds to physical y in [0,1]
        y = 0.5 * (x + 1.0)
        return math.sqrt(max(0.0, 1.0 - y * y))

    c_half = cheb_coeffs(raw_half, 64)
    for name, c in (
        ("bare pullback u*sqrt(2-u^2)", c_bare),
        ("weighted 2u^2 sqrt(2-u^2)", c_weight),
        ("raw half sqrt(1-y^2) on [0,1]", c_half),
        ("raw full sqrt(1-x^2) on [-1,1]", c_raw),
    ):
        print(
            f"  {name}: tail_K8={trunc_proxy(c, 8):.3e} "
            f"tail_K16={trunc_proxy(c, 16):.3e} tail_K32={trunc_proxy(c, 32):.3e} "
            f"|c16|={abs(c[16]):.3e} |c32|={abs(c[32]):.3e} |c48|={abs(c[48]):.3e}"
        )

    print("\nINTERIOR CUSP sqrt((x-x*)^2+eps^2), Chebyshev tail of pullbacks")
    # Use Chebyshev directly on the physical function and on pullbacks sampled
    # in xi then re-expressed... For a paired basis test, expand g(xi)=f(Phi(xi))
    # in Chebyshev xi. Report tail and stiffness max(1/|Phi'|).
    eps = 1e-3
    for xstar in (0.0, 0.7):
        def f(x, xstar=xstar):
            return math.sqrt((x - xstar) ** 2 + eps ** 2)

        c_id = cheb_coeffs(f, 64)
        # endpoint Tupu-like: Phi(xi)=1-0.5*(xi+1)^2 which maps [-1,1] onto [-1,1]? 
        # xi=-1 -> 1, xi=1 -> 1-0.5*4=1-2=-1. Yes onto [-1,1], dPhi=-(xi+1)=0 at xi=-1.
        def g_end(xi, f=f):
            phi = 1.0 - 0.5 * (xi + 1.0) ** 2
            return f(phi)

        c_end = cheb_coeffs(g_end, 64)
        # tracked compression at xstar, |gamma|=0.6 <1
        gamma = -0.6
        xs, phi, dphi = integrated_center_map(xstar, gamma, ngrid=64)
        # Chebyshev nodes are not this grid. Define g via inverting is unnecessary:
        # build g(xi)=f(Phi(xi)) using the same integrated map evaluated by
        # interpolating Phi. Easier: recompute Phi(xi) by integrating speed
        # analytically.
        # speed = 1 + gamma cos(pi(xi-xstar))
        # int speed = xi + (gamma/pi) sin(pi(xi-xstar)) - ( -1 + (gamma/pi) sin(pi(-1-xstar)) )
        def phi_of(xi, xstar=xstar, gamma=gamma):
            def S(z):
                return z + (gamma / PI) * math.sin(PI * (z - xstar))
            total = S(1.0) - S(-1.0)
            return -1.0 + 2.0 * (S(xi) - S(-1.0)) / total

        def dphi_of(xi, xstar=xstar, gamma=gamma):
            def S(z):
                return z + (gamma / PI) * math.sin(PI * (z - xstar))
            total = S(1.0) - S(-1.0)
            speed = 1.0 + gamma * math.cos(PI * (xi - xstar))
            return 2.0 * speed / total

        def g_tr(xi, f=f):
            return f(phi_of(xi))

        c_tr = cheb_coeffs(g_tr, 64)
        # stiffness on a grid
        grid = [-1.0 + 2.0 * i / 200 for i in range(201)]
        dps = [dphi_of(z) for z in grid]
        amin = min(abs(d) for d in dps)
        amax = max(abs(d) for d in dps)
        # endpoint map derivative -(xi+1), zero at endpoint: stiffness infinite
        print(
            f"  x*={xstar} eps={eps}: id tail32={trunc_proxy(c_id, 32):.3e} "
            f"endpoint-Tupu tail32={trunc_proxy(c_end, 32):.3e} "
            f"tracked gamma={gamma} tail32={trunc_proxy(c_tr, 32):.3e} "
            f"tracked min|Phi'|={amin:.4f} max|Phi'|={amax:.4f} "
            f"CFL_amp={1.0/amin:.3f} contrast={amax/amin:.3f}"
        )

    print("\nBURGERS u=-sin(xi_char), periodic, shock t=1")
    print("  Pullback sampled uniformly in xi, error is weighted x-L2 of Fourier truncation.")
    # For each t, gamma: Phi(xi)=xi + gamma sin(xi) on [0,2pi), Phi'=1+gamma cos.
    # gamma in (-1,1). gamma=-0.8 compresses at xi=0 where the shock forms.
    N = 128
    kcut = 16
    for t in (0.5, 0.8, 0.9, 0.95):
        print(f"  t={t} (J_lagrangian_min={1-t:.3f})")
        for gamma in (0.0, -0.5, -0.8, -0.95):
            vals = []
            wts = []
            umax = 0.0
            for j in range(N):
                xi = 2.0 * PI * j / N
                dphi = 1.0 + gamma * math.cos(xi)
                x = xi + gamma * math.sin(xi)
                # wrap x into [0, 2pi) for the periodic field. Phi is a
                # diffeomorphism of the circle when |gamma|<1.
                x = x % (2.0 * PI)
                u = burgers_u(x, t)
                vals.append(u)
                wts.append(abs(dphi))
                umax = max(umax, abs(u))
            err = fourier_trunc_error(vals, wts, kcut)
            # wavespeed in xi for Phi_t=0: u_xi_speed = u / Phi'
            amp = 0.0
            for j in range(N):
                xi = 2.0 * PI * j / N
                dphi = 1.0 + gamma * math.cos(xi)
                amp = max(amp, abs(vals[j] / dphi))
            amp_ratio = amp / umax if umax else float("inf")
            # work proxy relative to uniform gamma=0, same N: steps scale with amp_ratio
            # representation quality is `err`. Figure of merit: err * amp_ratio
            # (smaller better) — accuracy per inverse-work if work ~ amp_ratio.
            print(
                f"    gamma={gamma:+.2f} trunc_err(k<{kcut})={err:.3e} "
                f"CFL_amp={amp_ratio:.3f} err*CFL={err*amp_ratio:.3e} "
                f"minPhi'={1-abs(gamma):.3f}"
            )
        # Lagrangian: u_tilde = -sin(xi) exactly, truncation error of a pure sine is 0
        # for kcut>1. Evolutionary CFL does not apply (u_t=0). Jacobian min=1-t.
        print(
            f"    Lagrangian u=-sin(xi): trunc_err=0 for kcut>1, "
            f"evolutionary_steps=0, Jacobian_min={1-t:.3f}, "
            f"invertibility dies at t=1 (not a CFL tax before the caustic)"
        )

    print("\nLITERAL dynamic x=1-u^2 does not track an interior shock.")
    print("  It is an endpoint fold, Jacobian 0 at the image of u=0,")
    print("  and the Burgers circle never sees that chart.")


if __name__ == "__main__":
    main()
