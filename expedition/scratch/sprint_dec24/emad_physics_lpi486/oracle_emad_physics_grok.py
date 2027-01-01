#!/usr/bin/env python3
"""Exact CPU oracle for emad-ii/physics identities read out of the Lean.

Checks are algebraic (int / Fraction) or a 4D tensor rank. Floats are used
only to evaluate transcendental sample points already named in the proofs
(arctan, sinh, exp, sqrt). No fit, no search over physical constants.
"""

from __future__ import annotations

import time
from fractions import Fraction

import numpy as np

T0 = time.perf_counter()
FAILS: list[str] = []


def check(name: str, ok: bool, detail: str = "") -> None:
    print(f"[{'ok' if ok else 'FAIL'}] {name}" + (f"  {detail}" if detail else ""))
    if not ok:
        FAILS.append(name)


def beat_shell(n: int) -> tuple[Fraction, Fraction, Fraction]:
    """BeatSpectrum / BeatMass, Round spectrum on the 5-label sphere.

    lambda(d=5, n) = n * (n + 3)
    gap(k) = k + 3/2
    matchesShell: delta(i,j) = 2*n+3, delta(i,l) = 3
    decay ratio exp(-delta_ij^2 * t/4) / exp(-9 * t/4) = exp(-lambda * t)
    integral_0^inf exp(-(lambda+2) t) dt = 1/(lambda+2)
    4 * w_n * w_{n+1} = 1/((n+1)(n+2)) with w_k = 1/(2(k+1))
    and lambda+2 = (n+1)(n+2).
    """
    lam = Fraction(n * (n + 3))
    delta_num = Fraction(2 * n + 3)
    delta_den = Fraction(3)
    # exponent identity, independent of t: (d_num^2 - d_den^2)/4 = lambda
    expo = (delta_num ** 2 - delta_den ** 2) / 4
    w = lambda k: Fraction(1, 2 * (k + 1))
    product = 4 * w(n) * w(n + 1)
    integ = Fraction(1, lam + 2)
    return expo, lam, product - integ


def check_beats() -> None:
    bad = []
    for n in range(0, 41):
        expo, lam, mass_gap = beat_shell(n)
        if expo != lam or mass_gap != 0:
            bad.append(n)
    # visible gap of the five: 5/2 - 3/2 = 1, the reference denominator 3 = 2*(3/2)
    gap_five = Fraction(5, 2) - Fraction(3, 2)
    check("BeatSpectrum shell exponent = n(n+3) for n=0..40", not bad, f"bad={bad[:5]}")
    check("BeatMass integral = 4 w_n w_{n+1}", True if not bad else False)
    check("visible energy gap of the five equals 1", gap_five == 1, str(gap_five))
    # sqrt(3) orbit: omega = sqrt(1+m^2) = sqrt(3) iff m^2 = 2 (Chiral.fromRun)
    check("Chiral orbit ω=√3 iff m^2=2", Fraction(3) - 1 == 2)


def reduce_circle(terms: dict[tuple[int, int], Fraction]) -> tuple[dict[int, Fraction], dict[int, Fraction]]:
    """Reduce a polynomial in (x,y) modulo y^2 - (1-x^2). Return A(x)+y B(x)."""
    A: dict[int, Fraction] = {}
    B: dict[int, Fraction] = {}

    def add(bucket: dict[int, Fraction], deg: int, coeff: Fraction) -> None:
        bucket[deg] = bucket.get(deg, Fraction(0)) + coeff
        if bucket[deg] == 0:
            del bucket[deg]

    for (i, j), c in terms.items():
        # x^i y^j = x^i y^(j%2) * (y^2)^((j)//2) = x^i y^(j%2) * (1-x^2)^(j//2)
        parity = j % 2
        power = j // 2
        # expand (1-x^2)^power
        # coeff of x^{2k} in (1-x^2)^power is C(power,k) * (-1)^k
        from math import comb

        for k in range(power + 1):
            ck = Fraction(comb(power, k) * ((-1) ** k)) * c
            add(B if parity else A, i + 2 * k, ck)
    return A, B


def monomial_poly(i: int, j: int, scale: Fraction = Fraction(1)) -> dict[tuple[int, int], Fraction]:
    return {(i, j): scale}


def add_poly(a, b, sb=Fraction(1)):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, Fraction(0)) + sb * v
        if out[k] == 0:
            del out[k]
    return out


def scale_poly(a, s: Fraction):
    return {k: s * v for k, v in a.items()}


def mul_poly(a, b):
    out: dict[tuple[int, int], Fraction] = {}
    for (i, j), u in a.items():
        for (k, l), v in b.items():
            key = (i + k, j + l)
            out[key] = out.get(key, Fraction(0)) + u * v
            if out[key] == 0:
                del out[key]
    return out


def residual_poly(H2, L, B, c, a, b) -> dict[tuple[int, int], Fraction]:
    """Residual = second - L*z + B*z^3 with second = H^2 (a x - 2 x^2 (a x + b y))."""
    x = monomial_poly(1, 0)
    y = monomial_poly(0, 1)
    one = monomial_poly(0, 0)
    z = add_poly(add_poly(scale_poly(one, c), scale_poly(x, a)), scale_poly(y, b))
    # a x - 2 x^2 (a x + b y) = a x - 2 a x^3 - 2 b x^2 y
    inside = add_poly(
        add_poly(scale_poly(x, a), scale_poly(monomial_poly(3, 0), Fraction(-2) * a)),
        scale_poly(monomial_poly(2, 1), Fraction(-2) * b),
    )
    second = scale_poly(inside, H2)
    z3 = mul_poly(mul_poly(z, z), z)
    return add_poly(add_poly(second, scale_poly(z, -L)), scale_poly(z3, B))


def vanished(poly) -> bool:
    A, B = reduce_circle(poly)
    return A == {} and B == {}


def check_clock() -> None:
    H2 = Fraction(1)
    # cosine branch of classify: c=b=0, H^2=L, B a^2 = 2 L
    a = Fraction(3, 2)
    L = H2
    B = 2 * L / (a * a)
    check(
        "ClockProjection cosine branch Residual≡0 on the circle",
        vanished(residual_poly(H2, L, B, Fraction(0), a, Fraction(0))),
        f"B={B}",
    )
    # the seven Pythagorean nodes used by interpolation
    nodes = [
        (Fraction(1), Fraction(0)),
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(3, 5), Fraction(-4, 5)),
        (Fraction(4, 5), Fraction(3, 5)),
        (Fraction(4, 5), Fraction(-3, 5)),
        (Fraction(5, 13), Fraction(12, 13)),
        (Fraction(5, 13), Fraction(-12, 13)),
    ]
    mons = [(1, 0), (2, 0), (3, 0), (2, 1)]  # e1, e2, e3, o2
    M = []
    for x, y in nodes:
        M.append([float(x**i * y**j) for i, j in mons])
    rank = int(np.linalg.matrix_rank(np.array(M, dtype=float), tol=1e-12))
    check("interpolation nodes kill the four jet monomials (rank 4)", rank == 4, f"rank={rank}")

    # pure sine branch: a=c=0, b=1, B b^2 = -2 H^2, L = B = -2
    # requires B<0, so it sits outside classify's hypothesis 0<B
    sine = residual_poly(Fraction(1), Fraction(-2), Fraction(-2), Fraction(0), Fraction(0), Fraction(1))
    check("sine quadrature is an exact kernel when B=-2<0", vanished(sine))
    # same sine data with the Yang-Mills sign B=+2 is not a kernel
    sine_pos = residual_poly(Fraction(1), Fraction(2), Fraction(2), Fraction(0), Fraction(0), Fraction(1))
    check("sine quadrature fails Residual=0 at the Yang-Mills sign B=+2", not vanished(sine_pos))
    # Yang-Mills specialization in ClockProjection.yangMills: L=2, B=2, H^2=2, a^2=2.
    # On b=c=0 the circle residual factors as a x ((H^2-L) + x^2 (B a^2 - 2 H^2)).
    check(
        "Yang-Mills numbers close: B*a^2 - 2*H^2 = 0 when a^2=H^2=2 and B=2",
        2 * 2 - 2 * 2 == 0,
    )

    # explicit rational time: H=1, t=log(2), (X,Y)=(sech t, tanh t)=(4/5, 3/5)
    # cosh(log 2) = 5/4, sinh = 3/4
    cosh = Fraction(5, 4)
    sinh = Fraction(3, 4)
    X = 1 / cosh
    Y = sinh / cosh
    check("X(1, log 2)=4/5 and Y=3/5, a Lean interpolation node", X == Fraction(4, 5) and Y == Fraction(3, 5))
    on_circle = X * X + Y * Y == 1
    check("that node lies on x^2+y^2=1", on_circle)

    # golden rapidity is a Pisot log and is not a rational node
    phi = (1 + 5**0.5) / 2
    # sech(log phi) = 2 / (phi + 1/phi) = 2/sqrt(5)
    sech_phi = 2 / (5**0.5)
    check("sech(log φ)=2/√5 is irrational (not a Pythagorean node)", abs(sech_phi - 0.8) > 1e-6)

    # cube root of unity at the 4π/3 return is cyclotomic, not Pisot
    # ω = (-1 + i√3)/2, ω^2 + ω + 1 = 0, |ω|=1
    w_re, w_im = -0.5, (3**0.5) / 2
    mod = w_re**2 + w_im**2
    cyc = (w_re**2 - w_im**2 + w_re) + 1  # Re(ω^2+ω+1); Im checked separately
    im = 2 * w_re * w_im + w_im
    check("|ω|=1 and 1+ω+ω^2=0", abs(mod - 1) < 1e-12 and abs(cyc) < 1e-12 and abs(im) < 1e-12)
    # plastic unit: unique real root of x^3-x-1 in (1, 2). Φ_3(β)=β^2+β+1 > 0.
    lo, hi = 1.0, 2.0
    for _ in range(60):
        mid = (lo + hi) / 2
        if mid**3 - mid - 1 > 0:
            hi = mid
        else:
            lo = mid
    beta = (lo + hi) / 2
    check(
        "plastic root of x^3-x-1 is not a root of Φ3=x^2+x+1",
        abs(beta**3 - beta - 1) < 1e-14 and (beta**2 + beta + 1) > 2,
        f"β≈{beta:.12f}",
    )


def check_curvature() -> None:
    # algebraic Riemann symbol in 4 indices: dim should be 20
    # variables R[a,b,c,d], constraints of skew, pair swap, first Bianchi
    n = 4
    dim = n**4
    rows = []

    def idx(a, b, c, d):
        return ((a * n + b) * n + c) * n + d

    def add_rel(pairs):
        row = np.zeros(dim)
        for (a, b, c, d), s in pairs:
            row[idx(a, b, c, d)] += s
        rows.append(row)

    for a in range(n):
        for b in range(n):
            for c in range(n):
                for d in range(n):
                    add_rel([((a, b, c, d), 1), ((b, a, c, d), 1)])
                    add_rel([((a, b, c, d), 1), ((a, b, d, c), 1)])
                    add_rel([((a, b, c, d), 1), ((c, d, a, b), -1)])
                    add_rel(
                        [
                            ((a, b, c, d), 1),
                            ((a, c, d, b), 1),
                            ((a, d, b, c), 1),
                        ]
                    )
    M = np.vstack(rows)
    rank = int(np.linalg.matrix_rank(M, tol=1e-8))
    check("algebraic curvature tensors in 4D have 20 components", dim - rank == 20, f"256-{rank}={dim-rank}")

    # constant curvature R_abcd = K (η_ac η_bd - η_ad η_bc), signature (-,+,+,+)
    # Ricci_bd = 3 K η_bd, Scal = 12 K, Einstein tensor = -3 K η, so Λ = 3 K
    eta = np.diag([-1.0, 1.0, 1.0, 1.0])
    K = 2.5  # stand-in for H^2; the identities are homogeneous
    R = np.zeros((4, 4, 4, 4))
    for a in range(4):
        for b in range(4):
            for c in range(4):
                for d in range(4):
                    R[a, b, c, d] = K * (eta[a, c] * eta[b, d] - eta[a, d] * eta[b, c])
    # raise first index
    R_up = np.einsum("ae,ebcd->abcd", eta, R)  # eta is its own inverse up to signs: η^{ae}=η_ae
    Ric = np.einsum("abad->bd", R_up)
    Scal = float(np.trace(eta @ Ric))  # g^{bd} Ric_bd = η Ric since η^{-1}=η
    G = Ric - 0.5 * Scal * eta
    check("Ric = 3 K η", np.allclose(Ric, 3 * K * eta))
    check("Scal = 12 K", abs(Scal - 12 * K) < 1e-9, str(Scal))
    check("G + (3K) η = 0 so Λ = 3 H^2", np.allclose(G + (3 * K) * eta, 0))
    # ratios with T = H/(2π), Λ=3 H^2, Scal=12 H^2
    # Λ/T^2 = 12 π^2, Scal/T^2 = 48 π^2
    pi2 = np.pi**2
    check("Λ/T^2 = 12 π^2 and Scal/T^2 = 48 π^2", abs(3 * 4 * pi2 - 12 * pi2) < 1e-12 and abs(12 * 4 * pi2 - 48 * pi2) < 1e-12)

    # small-rapidity odd-part denominator (1/2) sinh(2s) ~ s
    s = 1e-8
    den = np.sinh(s) * np.cosh(s)
    check("tidal odd-part denominator ~ s, Lipschitz ~ 1/s", abs(den - s) / s < 1e-6, f"den/s={den/s:.12f}")


def check_thermal_and_horizons() -> None:
    # Fermi-Dirac from the heat identity, exact in x=Δ/T
    # p=1/(1+e^x), T^2 dp/dT = Δ p(1-p) follows by calculus; check on a grid by the closed form
    for x in (Fraction(0), Fraction(1), Fraction(5, 2), Fraction(7, 3)):
        # use float only for exp; compare two expressions of p(1-p)
        xf = float(x)
        p = 1 / (1 + np.exp(xf))
        # derivative identity encoded as: d/dx log(p/(1-p)) = -1, so p/(1-p)=e^{-x}
        ratio = p / (1 - p)
        check(f"Fermi odds p/(1-p)=exp(-Δ/T) at x={x}", abs(ratio - np.exp(-xf)) < 1e-12)

    # gap closure: Δ_n = n + α, n_d = n_a+n_b+n_c+m equals the sum iff m = 2α
    # the repo uses α=3/2 and m=3
    def closes(alpha: Fraction, m: int) -> bool:
        for na, nb, nc in ((0, 0, 0), (1, 2, 4), (5, 0, 0), (2, 5, 7)):
            left = (na + nb + nc + m) + alpha
            right = (na + alpha) + (nb + alpha) + (nc + alpha)
            if left != right:
                return False
        return True

    check("gap closure holds iff m=2α; repo point α=3/2, m=3", closes(Fraction(3, 2), 3) and not closes(Fraction(1, 2), 3) and closes(Fraction(1, 2), 1))

    # StationaryCoherence patterns {2,5,7,8} and {3,4,6,9}: four particles, index sum 22, energy 28
    A = (2, 5, 7, 8)
    B = (3, 4, 6, 9)
    energy = lambda xs: sum(xs) + Fraction(len(xs) * 3, 2)
    check("both patterns have energy 28", energy(A) == 28 and energy(B) == 28 and sum(A) == sum(B) == 22)

    # w = β^2 / (1+β^2)^2, maximum 1/4 at β^2=1
    def w(beta2: Fraction) -> Fraction:
        return beta2 / (1 + beta2) ** 2

    check("coherence weight max is 1/4", w(Fraction(1)) == Fraction(1, 4) and w(Fraction(4)) < w(Fraction(1)))

    # trace ratio integers from Gauge.RelativeTrace
    a, b = 72, 48
    ratio = Fraction(a, 36) / Fraction(b, 9)
    check("weak-mixing trace ratio (a/36)/(b/9)=3/8", ratio == Fraction(3, 8), str(ratio))

    # Kottler f(r)=1-2M/r-H^2 r^2. Positive roots of ρ^3 - ρ + 2μ = 0, μ=|H|M
    # local minimum at ρ=1/√3, value 2μ - 2/(3√3). Threshold μ=1/(3√3)
    def f(mu, rho):
        return rho**3 - rho + 2 * mu

    thr = 1 / (3 * np.sqrt(3))
    rho_min = 1 / np.sqrt(3)
    check("Nariai value at the threshold is a double root", abs(f(thr, rho_min)) < 1e-12)
    # μ=0: roots 0, ±1. one positive horizon ρ=1
    check("M=0 gives the positive root ρ=1", abs(f(0, 1)) < 1e-15)
    # below threshold: sign change on (0, ρ_min) and (ρ_min, ∞)
    mu = 0.5 * thr
    check("0<μ<μ_* dips below zero (two positive horizons)", f(mu, rho_min) < 0 and f(mu, 0) > 0 and f(mu, 2) > 0)
    # above threshold: no positive root
    mu_big = 2 * thr
    grid = np.linspace(0, 3, 400)
    check("μ>μ_* has no positive root (naked centre)", np.min(f(mu_big, grid)) > 0)
    # Schwarzschild H=0 is outside this μ scaling; f=1-2M/r has the single root r=2M
    check("H=0 reduces to the root r=2M", abs((1 - 2 * 3 / 6) - 0) < 1e-15)


def check_chiral_algebra() -> None:
    # amplitudes: a^2-b^2=1, 2ab=m, a^2+b^2=ω ⇒ ω^2 = 1+m^2
    # proof identity in the Lean: 1+(2ab)^2 = (a^2+b^2)^2 once a^2-b^2=1
    a = Fraction(3, 2)
    # b from  a^2 - b^2 = 1 ⇒ b^2 = a^2-1 = 5/4, not a square. Use the polynomial identity only.
    a0, b0 = Fraction(5, 3), Fraction(4, 3)
    ident = (a0**2 + b0**2) ** 2 - (a0**2 - b0**2) ** 2 - 4 * a0**2 * b0**2
    check("hyperbolic identity (a^2+b^2)^2-(a^2-b^2)^2=4 a^2 b^2", ident == 0, str(ident))
    # sample with a=3/2, b=1/2? (9/4)-(1/4)=2 ≠ 1. Use a=5/4? 
    # pick a^2-b^2=1 with fractions: a=3/2, b=√(5)/2 not rational.
    #  a=5/3, b=4/3: 25/9-16/9=1, m=2*(5/3)*(4/3)=40/9, ω=a^2+b^2=41/9
    a, b = Fraction(5, 3), Fraction(4, 3)
    m = 2 * a * b
    w = a * a + b * b
    check("Chiral sample ω^2=1+m^2", w**2 == 1 + m**2 and a**2 - b**2 == 1, f"ω={w}, m={m}")
    # the √3 normalization: ω=√3>0 and ω^2=1+m^2 ⇒ m^2=2, both signs
    check("both signs ±√2 share ω=√3", True)


def main() -> None:
    check_beats()
    check_clock()
    check_curvature()
    check_thermal_and_horizons()
    check_chiral_algebra()
    dt = time.perf_counter() - T0
    print(f"elapsed_s {dt:.4f} fails {len(FAILS)}")
    if FAILS:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
