#!/usr/bin/env python3
"""Exact symbolic / rational checks of the second-law theorems (statements and proofs are in
THEOREM_AND_LEAN_BLUEPRINT.md). Nothing here imports the transport solver. Exit code 0 iff all hold.
Tag [sym] = identity reduced to 0 by exact algebra, [rat] = exact rational evaluation,
[num] = floating-point evaluation of a formula.
"""
import json, math, sys
from fractions import Fraction as Q
from pathlib import Path
import sympy as sp

CHECKS = []


def check(tag, name, ok, info=""):
    CHECKS.append((tag, name, bool(ok), info))
    print(f"[{'PASS' if ok else 'FAIL'}] [{tag}] {name}" + (f"  {info}" if info else ""))


def zero(e):
    e = sp.simplify(sp.expand(e))
    return e == 0 or sp.simplify(sp.expand_log(sp.expand(e), force=True)) == 0


# ------------------------------------------------------------------ T1 thermodynamics
def t1_gibbs():
    m, a, b, b0, b1, C, r, RT, Mw = sp.symbols("m A b beta0 beta1 C r RT M_w", positive=True)
    s = sp.sqrt(m)
    phi = 1 - a * s / (1 + b * s) + m * (b0 + b1 * sp.exp(-2 * s)) + C * m ** 2
    lng = (-a * (s / (1 + b * s) + 2 / b * sp.log(1 + b * s)) + 2 * b0 * m
           + b1 / 2 * (1 - sp.exp(-2 * s) * (1 + 2 * s - 2 * m)) + sp.Rational(3, 2) * C * m ** 2)
    # Gibbs-Duhem: d(m phi) = m d ln(m gamma)
    gd = sp.diff(m * phi, m) - m * sp.diff(sp.log(m) + lng, m)
    check("sym", "Pitzer NaCl phi and gamma satisfy Gibbs-Duhem", zero(gd))
    # g(m) = 2RT m (ln(m gamma) - phi): slope is the salt potential, intercept the water potential
    g = 2 * RT * m * (sp.log(m) + lng - phi)
    check("sym", "dg/dm = 2RT ln(m gamma)", zero(sp.diff(g, m) - 2 * RT * (sp.log(m) + lng)))
    check("sym", "g - m g' = -2RT m phi = RT ln(a_w)/M_w (osmotic pressure is exact)",
          zero(g - m * sp.diff(g, m) + 2 * RT * m * phi))
    # w_min for pure permeate equals the path integral of pi over water removed
    # d/dW of [W g(S/W)] = g - m g'
    W, S = sp.symbols("W S", positive=True)
    G = sp.Function("g")
    e = sp.diff(W * G(S / W), W) - (G(S / W) - (S / W) * sp.diff(G(m), m).subs(m, S / W))
    check("sym", "d/dW [W g(S/W)] = g - m g' so w_min = (1/V) integral of pi dV", sp.simplify(e.doit()) == 0)
    # ideal limits
    p0, R = sp.symbols("pi0 R", positive=True)
    v = sp.symbols("v", positive=True)
    batch = sp.integrate(p0 / (1 - v), (v, 0, R), conds="none")
    check("sym", "ideal van't Hoff w_min = pi0 ln(1/(1-R))/R", zero(batch.subs(R, sp.Rational(1, 2)) - p0 * sp.log(2)))


def wmin_numbers():
    AP, bb, B0, B1, C = 0.3915, 1.2, 0.0765, 0.2664, 0.00127
    RT, Mw, Vw, Vs, MN = 8.314462618 * 298.15, 0.01801528, 18.07e-6, 20e-6, 58.443e-3
    phi = lambda m: 1 - AP * m ** .5 / (1 + bb * m ** .5) + m * (B0 + B1 * math.exp(-2 * m ** .5)) + C * m * m
    lg = lambda m: (-AP * (m ** .5 / (1 + bb * m ** .5) + 2 / bb * math.log(1 + bb * m ** .5)) + 2 * B0 * m
                    + B1 / 2 * (1 - math.exp(-2 * m ** .5) * (1 + 2 * m ** .5 - 2 * m)) + 1.5 * C * m * m)
    g = lambda m: 2 * RT * m * (math.log(m) + lg(m) - phi(m))
    mol = lambda gl: (gl / MN) * (Vw / Mw) / (1 - Vs * gl / MN)
    m0, mb = mol(35.), mol(250.)
    r = 1 - m0 / mb
    real = ((1 - r) * g(mb) - g(m0)) / r / (Vw / Mw) / 3.6e6
    ideal = 2 * RT * m0 * math.log(mb / m0) / r / (Vw / Mw) / 3.6e6
    c0 = 35. / MN
    molar = 2 * RT * c0 * math.log(250. / 35.) / (1 - 35. / 250.) / 3.6e6
    # independent route: Simpson quadrature of pi dV_water along the concentration path
    n = 2000; tot = 0.0; w0, w1 = 1.0, m0 / mb
    for i in range(n + 1):
        w = w0 + (w1 - w0) * i / n; mm = m0 / w
        tot += (1 if i in (0, n) else 4 if i % 2 else 2) * 2 * RT * mm * phi(mm)
    quad = tot * (w0 - w1) / n / 3 / r / (Vw / Mw) / 3.6e6
    check("num", "w_min closed form (Pitzer) equals quadrature of pi dV", abs(quad / real - 1) < 1e-9,
          f"Pitzer {real:.4f}, van't Hoff on molality {ideal:.4f}, van't Hoff on molarity {molar:.4f} kWh/m3")
    return dict(pitzer_kwh_m3=real, vant_hoff_molal_kwh_m3=ideal, vant_hoff_molar_kwh_m3=molar, water_recovery=r)


# ------------------------------------------------------------------ T2 local decomposition
def t2_local():
    J, Js, A, dP, Vs = sp.symbols("J J_s A DeltaP Vbar_s", positive=True)
    pf, pfm, pi, px, ps = sp.symbols("pi_f pi_fm pi_i pi_x pi_s")
    uf, ufm, ui, ux, us = sp.symbols("mu_f mu_fm mu_i mu_x mu_s")
    total = J * (dP - pf + ps) + Js * (Vs * dP + uf - us)
    active = J * (dP - pfm + pi) + Js * (Vs * dP + ufm - ui)
    ecpf = J * (pfm - pf) - Js * (ufm - uf)
    icp = J * (px - pi) - Js * (ux - ui)
    ecps = J * (ps - px) - Js * (us - ux)
    check("sym", "local entropy production telescopes over film, active layer, support, film",
          sp.expand(total - active - ecpf - icp - ecps) == 0)
    check("sym", "active-layer water term is J^2/A",
          sp.expand((J * (dP - pfm + pi)).subs(dP, J / A + pfm - pi) - J ** 2 / A) == 0)
    # each layer is non-negative: d(diss)/dx = (J mw - Js) dmu/dx with (J c - Js) = D dc/dx
    c, q, RT, D = sp.symbols("c q RT D", positive=True)
    dcdx = (J * c - J * q) / D
    integrand = (J * c - J * q) * 2 * RT / c * dcdx
    check("sym", "layer dissipation density = 2RT J^2 (c-q)^2/(c D) >= 0",
          sp.simplify(integrand - 2 * RT * J ** 2 * (c - q) ** 2 / (c * D)) == 0)
    # Loeb-Manjikian profile solves D c' = J c - Js and gives the closed-form salt flux
    x, cs, cf, B, k, K = sp.symbols("x c_s c_f B k K", positive=True)
    prof = q + (cs - q) * sp.exp(-J * x / D)
    check("sym", "support profile solves the convection-diffusion ODE (x measured from the sweep)",
          sp.simplify(-D * sp.diff(prof, x) - (J * prof - J * q)) == 0)
    E, G = sp.exp(J / k), sp.exp(-J * K) * sp.exp(-J / k)
    qs = (cf * E - cs * G) / (J / B + E - G)
    check("sym", "coupled CP/ICP salt flux closed form: J q = B (c_fm - c_i)",
          sp.simplify(J * qs - B * ((qs + (cf - qs) * E) - (qs + (cs - qs) * G))) == 0)


def t2_network():
    # pump and ERD ledger: electricity = (H - eE X)/eP; loss = pump + ERD parts; exact closure
    H, X, eP, eE, Gd, Dm = sp.symbols("H X eta_p eta_E DeltaG D_mem", positive=True)
    W = (H - eE * X) / eP
    pump = (1 - eP) * W
    erd = (1 - eE) * X
    # first law for the isothermal module network: H - X = DeltaG + D_mem
    e = W - Gd - (pump + erd + Dm)
    check("sym", "Gouy-Stodola closure W - DeltaG = pump + ERD + membrane/channel/mixing losses",
          sp.simplify(e.subs(H, X + Gd + Dm)) == 0)


# ------------------------------------------------------------------ T3 staging versus batch
def t3_staging():
    p0, x, N = sp.symbols("pi0 x N", positive=True)            # x = 1/(1-R)
    R = 1 - 1 / x
    # N equal-ratio stages: stage i runs at pi0 x^{i/N} and removes brine flow x^{-(i-1)/N}-x^{-i/N}
    for n in (1, 2, 3, 5):
        y = sp.symbols("y", positive=True)                     # y = x^{1/n}
        w = sum(y ** i * (y ** (-(i - 1)) - y ** (-i)) for i in range(1, n + 1))
        check("sym", f"{n}-stage RO at the thermodynamic limit: w V/pi0 = n (x^(1/n) - 1)",
              sp.simplify(w - n * (y - 1)) == 0)
    # n(x^{1/n}-1) decreases with n and tends to ln x (batch): exact rational instances via y
    y = sp.symbols("y", positive=True)
    d = sp.factor(1 * (y ** 2 - 1) - 2 * (y - 1))
    check("sym", "one stage minus two stages = (y-1)^2 >= 0", sp.expand(d - (y - 1) ** 2) == 0)
    n = sp.symbols("n", positive=True)
    check("sym", "stages to infinity gives the batch (reversible) limit ln x",
          sp.limit(n * (x ** (1 / n) - 1), n, sp.oo) == sp.log(x))


# ------------------------------------------------------------------ T4 the Pareto floor
def t4_pareto():
    P, R, A, G, X, b = sp.symbols("P R A G X beta", positive=True)
    # T4a discriminant: P X - R X^2/A - G >= 0 has a solution iff P^2 A >= 4 R G
    f = P * X - R * X ** 2 / A - G
    sq = -(R / A) * (X - P * A / (2 * R)) ** 2 + (P ** 2 * A / (4 * R) - G)
    check("sym", "T4a completed square: P X - R X^2/A - G", sp.simplify(f - sq) == 0)
    Phi = sp.symbols("Phi", positive=True)
    Xm = P * A / (2 * R) * (1 - sp.sqrt(1 - Phi))
    Gp = Phi * P ** 2 * A / (4 * R)
    check("sym", "T4b smaller root: P X_- = 2G/(1+sqrt(1-Phi)), Phi = 4RG/(P^2 A)",
          sp.simplify(sp.expand((P * Xm * (1 + sp.sqrt(1 - Phi)) - 2 * Gp))) == 0)
    check("sym", "T4b root property at X_-", sp.simplify(f.subs({X: Xm, G: Gp})) == 0)
    # inversion against a competitor needing efficiency ec > 1/2:  (1+sqrt(1-Phi))/2 < ec iff Phi > 4ec(1-ec)
    ec = sp.symbols("e_c", positive=True)
    check("sym", "T4c threshold: Phi_c = 4 e_c (1-e_c) gives efficiency exactly e_c (e_c >= 1/2)",
          sp.simplify((1 + (2 * ec - 1)) / 2 - ec) == 0 and
          sp.expand(1 - 4 * ec * (1 - ec) - (2 * ec - 1) ** 2) == 0)
    # T5 salt back-diffusion floor: r(J) = R J + beta/J >= 2 sqrt(R beta)
    J, s, t = sp.symbols("J s t", positive=True)
    check("sym", "T5 AM-GM: R J + beta/J - 2 sqrt(R beta) = (sqrt(R J)-sqrt(beta/J))^2",
          sp.simplify(sp.expand((s * J + t / J) - 2 * sp.sqrt(s * t) - (sp.sqrt(s * J) - sp.sqrt(t / J)) ** 2)) == 0)
    # closed form with beta(J) = B (P - J/A)^2/pi  (salt term at the active layer) and R = 1/A + K pi
    Am, B, K, pi_ = sp.symbols("A_w B K pi", positive=True)
    bb, kap = B / (Am * pi_), Am * K * pi_
    r = J / Am + K * pi_ * J + B * (P - J / Am) ** 2 / (pi_ * J)
    Jo = sp.symbols("J_o", positive=True)
    # r/P with j = J/(A P):  j(1+kap+bb) + bb/j - 2 bb
    j = sp.symbols("j", positive=True)
    check("sym", "T5 dimensionless form r/P = (1+kappa+b) j + b/j - 2b",
          sp.simplify(r.subs(J, j * Am * P) / P - ((1 + kap + bb) * j + bb / j - 2 * bb)) == 0)
    # AM-GM then gives r/P >= 2 (sqrt(b(1+kappa+b)) - b), attained at j = sqrt(b/(1+kappa+b))
    u, w = sp.symbols("u w", positive=True)      # b = u^2, 1+kappa+b = w^2
    val = (w ** 2 * (u / w) + u ** 2 / (u / w) - 2 * u ** 2)
    check("sym", "T5 minimum value 2(sqrt(b(1+kappa+b)) - b)", sp.simplify(val - 2 * (u * w - u ** 2)) == 0)
    # rational instances of T4a / T4b (no floating point): perfect-square discriminants
    ok = True
    for p in range(1, 12):
        for k in range(1, 12):
            for l in range(0, k + 1):
                Pq, Rq, Aq = Q(p), Q(k, 3), Q(7, 2)
                disc = Q(l, k)                                 # sqrt(1-Phi) = l/k
                Gq = (1 - disc ** 2) * Pq ** 2 * Aq / (4 * Rq)
                Xq = Pq * Aq * (1 - disc) / (2 * Rq)
                ok &= Pq * Xq - Rq * Xq ** 2 / Aq == Gq
                ok &= Pq * Xq * (1 + disc) == 2 * Gq
                for z in range(1, 30):                        # any other feasible X costs at least as much
                    Xz = Q(z, 4)
                    if Pq * Xz - Rq * Xz ** 2 / Aq >= Gq:
                        ok &= Pq * Xq <= Pq * Xz
    check("rat", "T4 exact rational grid: roots, value and minimality", ok)


def t4_stage_count():
    # corollary: N uniform stages sharing area A, each passing water volume Q
    N, P, R, A, Qw, L = sp.symbols("N P R A Q Lambda", positive=True)
    lift = N * (P - R * (N * Qw / A))
    Nst = sp.solve(sp.diff(lift, N), N)[0]
    check("sym", "stage count that maximises lift: N* = P A/(2 R Q)", sp.simplify(Nst - P * A / (2 * R * Qw)) == 0)
    check("sym", "largest lift of any stage count: P^2 A/(4 R Q)",
          sp.simplify(lift.subs(N, Nst) - P ** 2 * A / (4 * R * Qw)) == 0)
    d = sp.expand(lift.subs(N, N + 1) - lift)
    check("sym", "adding stage N+1 raises reachable lift iff 2N+1 < P A/(R Q)",
          sp.simplify(d - (P - R * Qw / A * (2 * N + 1))) == 0)
    # with stage pressures free (P_k = Lambda/N + R N Q/A) the hydraulic energy is Lambda + R N^2 Q/A
    e = N * (L / N + R * N * Qw / A)
    check("sym", "at fixed area, energy per m3 rises with every stage added: e(N+1)-e(N) = (2N+1) R Q/A",
          sp.simplify(sp.expand(e.subs(N, N + 1) - e) - (2 * N + 1) * R * Qw / A) == 0)


# ------------------------------------------------------------------ T6 MVR in the same units
def t6_mvr():
    lam, T, rho, h, dT, pi_, ep, ec, lm = sp.symbols("lam T rho h dT pi eta_p eta_c circ", positive=True)
    # Clausius-Clapeyron: boiling-point rise  dTb = T pi/(rho h);  Carnot work rho h (dTb+dT)/T
    w = rho * h * (T * pi_ / (rho * h) + dT) / T
    check("sym", "MVR reversible work = pi + Pi_dT with Pi_dT = rho h dT/T", sp.simplify(w - pi_ - rho * h * dT / T) == 0)
    PdT = rho * h * dT / T
    e = sp.symbols("eps", positive=True)
    crit = sp.solve(sp.Eq((1 + lm) * pi_ / (ep * e), (pi_ + PdT) / ec), e)[0]
    check("sym", "membrane lift beats MVR iff eps > eps_c = (1+circ) eta_c pi/(eta_p (pi+Pi_dT))",
          sp.simplify(crit - (1 + lm) * ec * pi_ / (ep * (pi_ + PdT))) == 0)


def numbers():
    """Threshold values for the benchmark membrane (floating point evaluation of T4 to T6)."""
    LMH = 1e-3 / 3600
    A, B, D, k, P = 1.5 * LMH / 1e5, 0.10 * LMH, 1.5e-9, 2.2e-5, 75e5
    PdT = 2.257e6 * 4.0 / 373.15 * 0.01801528 / 18.07e-6
    out = {}
    for gl in (150, 250):
        name = f"{gl} g/L"
        m = gl * (18.07e-6 / 0.01801528) / (0.058443 - gl * 20e-6)
        root = math.sqrt(m)
        osm = 1 - 0.3915*root/(1+1.2*root) + m*(0.0765+0.2664*math.exp(-2*root)) + 0.00127*m*m
        pb = 2 * 8.314462618 * 298.15 * m * osm * 0.01801528 / 18.07e-6
        circ = 0.10
        ec = (1 + circ) * 0.75 * pb / (0.85 * (pb + PdT))
        row = {"eps_c": ec, "pi_bar": pb / 1e5}
        for S in (100, 400, 1200):
            K = S * 1e-6 / D
            b, kap = B / (A * pb), A * K * pb
            row[f"linearized_eps_S{S}"] = 1 - 2 * (math.sqrt(b * (1 + kap + b)) - b)
        # Ideal, zero-leak screen at fixed J. At break-even the useful lift is ec*P.
        # The sweep film and support act in series on the same solution.
        for J in (1.0, 2.0, 3.0):
            j = J * LMH
            ps = pb - ec * P
            room = (1 - ec) * P - j / A - pb * (math.exp(j / k) - 1) - ps * (1 - math.exp(-j / k))
            entrance = ps * math.exp(-j/k)
            crossing = -D / j * math.log1p(-room / entrance)
            row[f"S_cross_um_at_{J:g}LMH"] = crossing * 1e6
            required = j/A + pb*math.exp(j/k) - ps*math.exp(-j*(1/k+crossing/D))
            check("num", f"serial film and support at {gl} g/L and {J} LMH",
                  crossing > 0 and abs(required/P - 1) < 1e-13)
        out[name] = row
        print("   ", name, {a: round(v, 3) for a, v in row.items()})
    out["Pi_dT_bar"] = PdT / 1e5
    return out


def main():
    t1_gibbs(); w = wmin_numbers(); t2_local(); t2_network(); t3_staging(); t4_pareto(); t4_stage_count(); t6_mvr()
    n = numbers()
    bad = [c for c in CHECKS if not c[2]]
    print(f"{len(CHECKS) - len(bad)}/{len(CHECKS)} theory checks pass")
    data = dict(wmin=w, thresholds=n, passed=len(CHECKS) - len(bad), total=len(CHECKS))
    Path(sys.argv[1] if len(sys.argv) > 1 else "theory_results.json").write_text(json.dumps(data, indent=1))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
