#!/usr/bin/env python3
"""Independent, standard-library audit. Only the JSON crosses the process boundary."""
import argparse
import copy
from concurrent.futures import ProcessPoolExecutor
import multiprocessing
import json
import math
from math import exp, log, fsum, sqrt, pi
from decimal import Decimal, localcontext

RT, VA, EQ = 0.0256926, 1.229, 0.056
GIBBS = 6 * (VA - EQ)
SITES, E = 1.5e15, 1.602176634e-19
Q = SITES * E
BULK, DEPTH, DIFF = 6.5e-7 * 6.02214076e23, 0.005, 2e-5
SUPPLY = BULK * DIFF / DEPTH / SITES
REFERENCE = dict(k=[1000, 100, 1000, 1000, 10], alpha=1.3, delta=0.6,
                 alpha_H=0.6, delta_H=0.1, C_dl=20, RT=RT, sites=SITES, anode=VA,
                 E0=EQ, n_e=6, z=[0, 1, 5, 1, 1], beta=[0, .5, .1, .5, .5],
                 Rs=1, k_tafel=0, w_HH=0, w_HN=0, k_hop=1e6, shift=0)


class Failure(RuntimeError):
    pass


def check(ok, what):
    if not ok:
        raise Failure(what)


def near(x, y, what, rel=3e-7, abs_tol=2e-12):
    check(math.isfinite(x) and math.isfinite(y) and math.isclose(x, y, rel_tol=rel, abs_tol=abs_tol),
          f"{what} {x} vs {y}")


def dist(x, y):
    return max(abs(a-b) for a, b in zip(x, y, strict=True))


def times(a, b):
    cols = list(zip(*b))
    return [[sum(i*j for i, j in zip(row, col)) for col in cols] for row in a]


def factor(m):
    """Pivoted elimination. Retain the factors for tangent vectors."""
    n = len(m)
    piv = list(range(n))
    for k in range(n):
        r = max(range(k, n), key=lambda i: abs(m[i][k]))
        m[r], m[k] = m[k], m[r]
        piv[k], piv[r] = piv[r], piv[k]
        a = m[k]
        for i in range(k+1, n):
            b = m[i]
            t = b[k] / a[k]
            b[k] = t
            for j in range(k+1, n):
                b[j] -= t*a[j]

    def apply(v):
        x = [v[i] for i in piv]
        for i, row in enumerate(m):
            for j in range(i):
                x[i] -= row[j]*x[j]
        for i in range(n-1, -1, -1):
            row = m[i]
            for j in range(i+1, n):
                x[i] -= row[j]*x[j]
            x[i] /= row[i]
        return x
    return apply


def drive(x):
    g, u, v, a, b, t = x
    d = 1/(1+exp(b-a))
    return g, (u, v), (exp(t)*d, exp(t)*(1-d))


def physical(y, circuit, film):
    e, b, h = y[:3]
    return min(e, 1-e-b-h, b, h) > 0 and (not circuit or abs(y[3]) < 2) and (not film or y[4] > 0)


# Three-stage Radau IIA collocation. The mesh restarts at each discontinuity.
Z = sqrt(6)
A = (((88-7*Z)/360, (296-169*Z)/1800, (-2+3*Z)/225),
     ((296+169*Z)/1800, (88+7*Z)/360, (-2-3*Z)/225),
     ((16-Z)/36, (16+Z)/36, 1/9))


class Cell:
    """Coordinates are vacancy, N2H, H, optional interface V and film concentration."""
    def __init__(self, g, hh=0., hn=0., tafel=0., resistance=0., cap=20., film=False):
        self.g, self.hh, self.hn, self.tafel = g, hh, hn, tafel
        self.r, self.c, self.film = resistance, cap*1e-6, film
        self.n = 3 + bool(resistance) + film
        check(not film or resistance > 0, "film requires circuit")
        self.base = (g, .3*g+.6, -6*EQ-1.3*g-.6, .6*g+.1)

    def eval(self, y, us, audit=False):
        e, b, h = y[:3]
        a = 1-e-b-h
        u, c = y[3] if self.r else us, y[4] if self.film else 1.
        g0, g1, g2, gh = self.base
        w, m = self.hn, self.hh
        gh += w*(1-e-h)+m*h
        dg = (g0+w*h, g1+u, g2-w*h+5*u, gh+u, u-gh, -2*gh)
        # Split barriers directly. No saturation of the forward or reverse law.
        f0, r0 = 1000., 1000*exp(dg[0]/RT)
        f1, r1 = 100*exp(-.5*dg[1]/RT), 100*exp(.5*dg[1]/RT)
        f2, r2 = 1000*exp(-.1*dg[2]/RT), 1000*exp(.9*dg[2]/RT)
        f3, r3 = 1000*exp(-.5*dg[3]/RT), 1000*exp(.5*dg[3]/RT)
        f4, r4 = 10*exp(-.5*dg[4]/RT), 10*exp(.5*dg[4]/RT)
        f5, r5 = self.tafel*exp(gh/RT), self.tafel*exp(-gh/RT)
        plus = (f0*c*e, f1*a, f2*b, f3*e, f4*h, f5*h*h)
        minus = (r0*a, r1*b, r2*e, r3*h, r4*e, r5*e*e)
        v = [l-r for l, r in zip(plus, minus)]
        dn = v[1]-v[2]
        dh = v[3]-v[4]-2*v[5]
        current = v[1]+5*v[2]+v[3]+v[4]
        rhs = [v[2]-v[0]-dh, dn, dh]
        terminal = (u-us)/(self.r*Q) if self.r else current
        if self.r:
            rhs.append((current-terminal)*Q/self.c)
        if self.film:
            rhs.append((SUPPLY*(1-c)-v[0])*SITES/(BULK*DEPTH))
        if audit:
            check(physical(y, self.r, self.film), "nonpositive collocation state")
            near(sum(dg[:3]), 6*(u-EQ), "N path")
            near(dg[3]+dg[4], 2*u, "H path")
            near(2*dg[3]+dg[5], 2*u, "Tafel path")
            heat = 0.
            for j, (l, r, k, kback, beta, pref) in enumerate(zip(
                    plus, minus, (f0, f1, f2, f3, f4, f5), (r0, r1, r2, r3, r4, r5),
                    (0., .5, .1, .5, .5, .5), (1000, 100, 1000, 1000, 10, self.tafel))):
                if pref:
                    near(log(k/kback), -dg[j]/RT, "local balance")
                    near(log(k/pref), -beta*dg[j]/RT, "barrier split")
                    s = (l-r)*log(l/r)
                    check(s >= 0, "negative entropy production")
                    heat += s*RT
            diffusion = -RT*SUPPLY*(1-c)*log(c)
            check(diffusion >= 0, "negative diffusion heat")
            gas = v[4]+v[5]
            power = (VA-us)*terminal
            return v + [terminal, current, power, max(power, 0.), self.r*Q*terminal**2,
                        (VA-u)*current, max(-gas, 0.), heat, diffusion, SUPPLY*(1-c),
                        max(current, 0.)]
        # Analytic reduced Jacobian. N2 coverage is eliminated by the site balance.
        t0 = -minus[0]/RT
        t1 = -.5*(plus[1]+minus[1])/RT
        t2 = -(.1*plus[2]+.9*minus[2])/RT
        t3 = -.5*(plus[3]+minus[3])/RT
        t4 = -.5*(plus[4]+minus[4])/RT
        t5 = -.5*(plus[5]+minus[5])/RT
        cols = [(f0*c+r0, -f1, -r2, f3-w*t3, -r4+w*t4, -2*r5*e+2*w*t5),
                (r0, -f1-r1, f2, 0., 0., 0.),
                (r0+t0*w, -f1, -w*t2, -r3+t3*(m-w), f4-t4*(m-w), 2*f5*h-2*t5*(m-w))]
        if self.r:
            cols.append((0., t1, 5*t2, t3, t4, 0.))
        if self.film:
            cols.append((f0*e, 0., 0., 0., 0., 0.))
        jac = []
        for i, (l, p, q, s, t, z) in enumerate(cols):
            hh = s-t-2*z
            col = [q-l-hh, p-q, hh]
            if self.r:
                col.append((p+5*q+s+t-(1/(self.r*Q) if i == 3 else 0))*Q/self.c)
            if self.film:
                col.append((-l-(SUPPLY if i == 4 else 0))*SITES/(BULK*DEPTH))
            jac.append(col)
        return rhs, list(zip(*jac))

    def step(self, y, us, dt, tangents):
        n = self.n
        z = [y]*3
        for _ in range(14):
            f, j = zip(*(self.eval(s, us) for s in z))
            m, res = [], []
            for i, row in enumerate(A):
                for r in range(n):
                    res.append(y[r]-z[i][r]+dt*(row[0]*f[0][r]+row[1]*f[1][r]+row[2]*f[2][r]))
                    line = [(-dt*row[k])*x for k in range(3) for x in j[k][r]]
                    line[n*i+r] += 1.
                    m.append(line)
            solve = factor(m)
            delta = solve(res)
            if max(map(abs, delta)) < 3e-15:
                break
            z = [[p+delta[i*n+k] for k, p in enumerate(s)] for i, s in enumerate(z)]
        else:
            raise Failure("collocation Newton iteration")
        # Differentiate the implicit stage equations, not the iteration history.
        return z, [solve(v*3)[-n:] for v in tangents]

    def period(self, y, levels, durations, refine, audit):
        n = self.n
        tangents = [[float(i == j) for j in range(n)] for i in range(n)]
        moments, starts, extrema = [], [], []
        for us, length in zip(levels, durations):
            starts.append(y)
            t, step = 0., min(length, 1.e-8)
            parts = []
            if audit:
                extrema.append((y, self.eval(y, us, True)))
            while t < length:
                end = min(length, t+step)
                h = (end-t)/refine
                for _ in range(refine):
                    z, tangents = self.step(y, us, h, tangents)
                    y = z[-1]
                    if audit:
                        for w, s in zip(A[-1], z):
                            out = self.eval(s, us, True)
                            parts.append([h*w*v for v in out])
                            extrema.append((s, out))
                t, step = end, step*1.42
            if audit:
                moments.append([fsum(col) for col in zip(*parts)])
        return y, list(zip(*tangents)), moments, starts, extrema

    def shoot(self, levels, dt, y, refine):
        n = self.n
        for _ in range(16):
            end, m, *_ = self.period(y, levels, dt, refine, False)
            if dist(end, y) < 2e-13 and physical(y, self.r, self.film):
                break
            step = factor([[float(i == j)-v for j, v in enumerate(row)] for i, row in enumerate(m)])
            dy = step([v-u for v, u in zip(end, y)])
            for k in range(14):
                trial = [a+b*2**(-k) for a, b in zip(y, dy)]
                if physical(trial, self.r, self.film):
                    y = trial
                    break
            else:
                y = end
        else:
            raise Failure(f"periodic shooting {levels} {dt} {y}")
        end, m, moments, starts, sample = self.period(y, levels, dt, refine, True)
        gap = dist(end, y)
        check(gap < 1e-10, "period mismatch")
        # A submultiplicative norm of a matrix power bounds all Floquet moduli.
        mp, bound = m, math.inf
        for i in range(32):
            norm = max(sum(map(abs, row)) for row in mp)
            bound = min(bound, max(norm, 1e-100)**(1/2**i))
            if norm < 1.e-80:
                break
            mp = times(mp, mp)
        check(bound < 1, f"Floquet test inconclusive {bound}")
        T = sum(dt)
        v = [sum(col)/T for col in zip(*moments)]
        j, gas = v[2], v[4]+v[5]
        err = max(abs(v[0]-j), abs(v[1]-j), abs(v[3]-v[4]-2*v[5]), abs(v[6]-6*j-2*gas))
        if self.film:
            err = max(err, abs(v[15]-j))
        check(err < 1e-6, f"cycle stoichiometry {err}")
        u, w = levels
        q = self.c/Q
        jump = 0 if self.r else q*abs(u-w)*(VA-min(u,w))/T
        # Ideal voltage steps use a separate one-way charging term. A physical
        # source already includes capacitor and resistor work at its terminals.
        one_way = v[9]+jump+2*VA*v[12]
        signed = v[8]+(0 if self.r else q*(u-w)**2/T)
        phase_feed = sum(max(-a[4]-a[5], 0.) for a in moments)/T
        phase_power = sum(max(a[8], 0.) for a in moments)/T+jump+2*VA*phase_feed
        first = abs(v[8]-v[10]-v[11])
        entropy_error = abs(v[11]-GIBBS*j-2*VA*gas-v[13]-v[14])
        check(first < 1e-4*max(1., abs(v[8])), f"electrical balance {first}")
        check(entropy_error < 1e-4*max(1., abs(v[11])), f"heat balance {entropy_error}")
        check(j > 0 and one_way >= j*GIBBS, "energy creation")
        return dict(TOF=j, closure=gap, floquet_bound=bound, mass_charge_error=err,
                    phase_eta=GIBBS*j/phase_power, phase_FE=6*j/(6*j+2*(gas+phase_feed)),
                    eta=GIBBS*j/one_way, FE_product=6*j/(6*j+2*(gas+v[12])),
                    FE_cathodic=6*j/v[16], net_electrons=v[7], H2_feed=v[12], H2_net=gas,
                    power=one_way, signed_electric=signed, resistance_heat=v[10], step_charge=jump,
                    reaction_heat=v[13], diffusion_heat=v[14], first_law_error=first,
                    heat_error=entropy_error, turnovers_per_J=j/(one_way*E),
                    peak_A_cm2=Q*max(abs(o[6]) for _, o in sample),
                    peak_faradaic_A_cm2=Q*max(abs(o[7]) for _, o in sample),
                    min_film=min(s[4] for s, _ in sample) if self.film else 1.,
                    V_span=(max(s[3] for s, _ in sample)-min(s[3] for s, _ in sample)) if self.r else abs(u-w),
                    states=starts, samples=len(sample))


def static_bounds(l, h, u, v):
    """Upper J and lower H/N for any descriptor in [l,h], voltage in [u,v].
    Eliminate both N adsorbates by back substitution per vacant site."""
    f = 100*exp(-(.3*l+.6+u)/ (2*RT))
    t = 1000*exp(.1*(6*EQ+1.3*h+.6-5*u)/RT)
    b = 1.e4/f
    d = 1000*exp(.9*(-6*EQ-1.3*h-.6+5*u)/RT)
    a = 1000*(-math.expm1(6*(u-EQ)/RT))/(1+1000*exp(l/RT)/f*(1+b/t))
    x = exp(v/RT)
    w = exp(-(.6*h+.1)/RT)
    hyd = w*(100+x)/(1+100*x)
    gas = 1000*sqrt(w/x)*max(0., 1-x*x)/(1+100*x)
    return 1/((1+hyd)/a + 1/f + (1+b/f)*(1+d/a)/t), gas/a


def dc(g, u):
    j, ratio = static_bounds(g, g, u, u)
    check(u <= 0, "static witness needs nonpositive potential")
    p = (VA-u)*(6+2*ratio)*j
    return dict(G=g, U=u, TOF=j, FE=3/(3+ratio), eta=GIBBS*j/p, power=p,
                turnovers_per_J=j/(p*E))


def exclude(rate, eta):
    """Floating branch and bound. Guard comparisons, no claim of directed rounding."""
    stack = [(-1.5, 1.5, -1.6, EQ)]
    count = 0
    while stack:
        l, h, u, v = stack.pop()
        count += 1
        j, ratio = static_bounds(l, h, u, v)
        if j*(1+1e-11) < rate:
            continue
        if v <= 0 and GIBBS*(1+1e-11) < eta*(VA-v)*(6+2*ratio):
            continue
        check(h-l > 1e-12 and count < 1000000, f"DC exclusion unresolved near {l}, {u}")
        if h-l > v-u:
            mid = (l+h)/2
            stack.extend([(l, mid, u, v), (mid, h, u, v)])
        else:
            mid = (u+v)/2
            stack.extend([(l, h, u, mid), (l, h, mid, v)])
    return dict(boxes=count, excluded_TOF=rate, eta_floor=eta)


def power_match(budget):
    """A feasible DC witness. For each G solve for the voltage on the power boundary."""
    def point(g):
        l, h = -1.6, 0.
        for _ in range(52):
            u = (l+h)/2
            if dc(g, u)['power'] <= budget:
                h = u
            else:
                l = u
        return dc(g, h)
    seed = max((point(i/100) for i in range(-150,151)), key=lambda p: p["TOF"])["G"]
    l, h = seed-.02, seed+.02
    for _ in range(56):
        u, v = (2*l+h)/3, (l+2*h)/3
        if point(u)['TOF'] < point(v)['TOF']:
            l = u
        else:
            h = v
    found = point(l)
    check(found['power'] <= budget, "power cap")
    cap = found['TOF']*1.0001
    return dict(witness=found, exclusion=exclude(cap, GIBBS*cap/budget))


def dec(v):
    return Decimal(str(v))


def add(a, b, weight=1):
    return [[x+weight*y for x, y in zip(row, col)] for row, col in zip(a, b)]


def pade(edges, rates, duration, n):
    """Row generator, diagonal [8/8] Pade and its integrated rational action."""
    w = [[Decimal(0)]*n for _ in range(n)]
    for (i, j), (f, b) in zip(edges, rates, strict=True):
        w[i][i] -= f
        w[i][j] += f
        w[j][j] -= b
        w[j][i] += b
    t, m = dec(duration), 0
    while max(-w[i][i] for i in range(n))*t > dec(.02):
        t /= 2
        m += 1
    ident = [[Decimal(int(i == j)) for j in range(n)] for i in range(n)]
    power = num = den = ident
    integ = [[Decimal(0)]*n for _ in range(n)]
    for k in range(1, 9):
        coef = t*(9-k)/(k*(17-k))
        if k % 2:
            integ = add(integ, power, 2*coef)
        power = [[coef*z for z in row] for row in times(power, w)]
        num = add(num, power)
        den = add(den, power, (-1)**k)
    inv = factor(den)
    p, s = (list(zip(*(inv(col) for col in zip(*x)))) for x in (num, integ))
    for _ in range(m):
        s = add(s, times(p, s))
        p = times(p, p)
    return p, s


def periodic(edges, pairs, timespan):
    n = 1+max(max(e) for e in edges)
    maps = [pade(edges, r, t, n) for r, t in zip(pairs, timespan, strict=True)]
    prod = maps[0][0]
    for p, _ in maps[1:]:
        prod = times(prod, p)
    sys = [[prod[j][i]-int(i == j) for j in range(n)] for i in range(n-1)]+[[Decimal(1)]*n]
    y = factor(sys)([Decimal(0)]*(n-1)+[Decimal(1)])
    start, flux = [], []
    for (p, s), rates in zip(maps, pairs):
        start.append(list(map(float, y)))
        check(min(y) > 0 and abs(sum(y)-1) < dec(1e-20), "stochastic propagator")
        m = times([y], s)[0]
        flux.append([float((m[i]*a-m[j]*b)/sum(map(dec, timespan))) for (i, j), (a, b) in zip(edges, rates)])
        y = times([y], p)[0]
    gap = dist(start[0], list(map(float, y)))
    check(gap < 1e-10, "Pade closure")
    # Total variation contraction on the mass-zero subspace.
    contraction = max(float(sum(abs(i-j) for i, j in zip(a, b))/2) for a in prod for b in prod)
    return start, flux, contraction


def rate_law(g, u, p, claimed=None):
    n = p["alpha"]*g+p["delta"]
    h = p["alpha_H"]*g+p["delta_H"]
    dg = [g, n-g+u, 6*(u-EQ)-n-u, h+u, u-h]
    near(fsum(dg[:3]), 6*(u-EQ), "nitrogen cycle")
    near(fsum(dg[3:]), 2*u, "hydrogen cycle")
    pairs = []
    for j, d in enumerate(dg):
        beta, k = p["beta"][j], p["k"][j]
        a = dec(d)/dec(RT)
        b = dec(beta)
        # One transition state viewed from both sides.
        log_f = dec(k).ln()-b*a
        pair = (log_f.exp(), (log_f+a).exp())
        if claimed is not None:
            near(claimed["delta_G_RT"][j], float(a), "step sign")
            pair = dec(claimed["kf"][j]), dec(claimed["kb"][j])
        f, r = map(float, pair)
        check(min(f, r) > 0, "positive rates")
        near(log(r/f), d/RT, "detailed balance", abs_tol=1e-8)
        near(log(f/k), -beta*d/RT, "BEP split", abs_tol=1e-8)
        pairs.append(pair)
    return dg, pairs


def waveform(v, res=None):
    x, kind, k = v['x'], v.get('kind', 0), v.get('K', 2)
    if kind == 0:
        check(len(x) == 2*k+2, "phase count")
        weights = [exp(a) for a in x[k+1:-1]]
        return x[1:1+k], [w*exp(x[-1])/sum(weights) for w in weights]
    _, m, amp, t = x
    n = 2 if kind == 1 else res or v["stairs"]
    phase = [(i+.5)/n for i in range(n)]
    a = [1., -1.] if kind == 1 else [math.sin(2*pi*s) if kind == 2 else 2*s-1 for s in phase]
    return [m+amp*z for z in a], [exp(t)/n]*n


def replay(v, p, cert=None, res=None):
    levels, dt = waveform(v, res)
    x = v['x']
    one_way = v.get("account", "one_way") == "one_way"
    T, k = sum(dt), v.get('kind', 0)
    energies, pairs = zip(*(rate_law(x[0], u, p) for u in levels))
    start, flux, contract = periodic([(0, 1), (1, 2), (2, 0), (0, 3), (3, 0)], pairs, dt)
    if cert:
        check(len(cert["phases"]) == 2, "two phases")
        for i, ph in enumerate(cert['phases']):
            near(ph['U'], levels[i], "phase voltage")
            near(ph['dt'], dt[i], "phase time")
            rate_law(x[0], levels[i], p, ph)
            check(dist(start[i], ph["start"]) < 1e-10, "phase state")
            check(dist(flux[i], ph["flux"]) < 1e-8, "phase extents")
    if "orbit" in v:
        o = v["orbit"]
        check(dist(levels, o["U"]) < 1e-9 and dist(dt, o["dt"]) < 1e-7, "orbit drive")
        check(max(dist(a, b) for a, b in zip(o["start"], start, strict=True)) < 1e-9, "orbit state")
    j0, j1, j, h3, h = map(fsum, zip(*flux))
    near(j0, j, "N balance", abs_tol=1.e-9)
    near(j1, j, "N activation", abs_tol=1.e-9)
    near(h3, h, "H balance", abs_tol=1.e-9)
    q = p["C_dl"]*1e-6/Q
    rc = p["Rs"]*p["C_dl"]*1e-6
    current = [s[1]+5*s[2]+s[3]+s[4] for s in flux]
    h_in = fsum(max(-v[4], 0.) for v in flux)
    h_out = fsum(max(v[4], 0.) for v in flux)
    heat = 0.
    for i, (s, d) in enumerate(zip(flux, energies)):
        dissipated = -fsum(a*b for a, b in zip(s, d))
        heat += dissipated
        def mix(y):
            return fsum(a*log(a) for a in y)*RT/T
        check(dissipated+mix(start[i])-mix(start[(i+1) % len(start)]) >= -1.e-8, "phase heat")
    power = fsum((VA-u)*i for u, i in zip(levels, current))
    near(power, GIBBS*j+2*VA*h+heat, "first law", abs_tol=1e-10)
    n = len(levels)
    cap, slew = 0., [0.]*n
    if k < 2:
        for u, dest in zip(levels, levels[1:]+levels[:1]):
            cap += q/T*(max(0., u-dest)*(VA-dest) if one_way else .5*(u-dest)**2)
    else:
        center, amp = x[1:3]
        if k == 2:
            om = 2*pi/T
            cap = q*rc*(amp*om)**2/(2*(1+(om*rc)**2))
            slew = [amp*om*math.cos(2*pi*(i+.5)/n) for i in range(n)]
        else:
            slew = [2*amp/T]*n
            cap = q*rc*slew[0]**2 + q/T*(max(0., 2*amp)*(VA-center+amp) if one_way else 2*amp**2)
    if one_way:
        power = sum(max(0., (a-q*b/n)*(VA-u)) for a, b, u in zip(current, slew, levels))
    power += 2*VA*h_in+cap
    out = dict(TOF=j, FE=3*j/(3*j+h_out), eta=GIBBS*j/power, power=power, cap=cap,
               dissipation=heat, h2_in=h_in, h2_out=h_out,
               peak_phase_current=max(abs(a)*T/b for a, b in zip(current, dt)))
    if res is None:
        for name, value in out.items():
            near(value, v["score"][name], name, rel=3e-6, abs_tol=2e-9)
        check(0 <= v["score"]["closure"] < 1e-10, "reported closure")
    return dict(TOF=j, FE=out["FE"], eta=out["eta"], contraction=contract)


def certificate(r):
    c, h = r["certificate"], r["headline"]
    check(c['params'] == REFERENCE, "model constants")
    check(r["constants"].keys() == REFERENCE.keys() | {"N2_limit_per_cm2_s"} and
          all(r["constants"][k] == v for k, v in REFERENCE.items()), "reference constants")
    check(c["account"] == h["account"] == "one_way" and h["eta_target"] == .5, "contract")
    check(c["claims"] == h["score"], "claims mismatch")
    near(c["G"], h["x"][0], "descriptor")
    g = c["step_energy"]
    near(sum(g[:3]), -6*EQ, "loop energy")
    near(sum(g[3:]), 0, "HER cycle")
    check(dist(g, rate_law(c["G"], 0, REFERENCE)[0]) < 2e-10, "adsorption scaling")
    ans = replay(h, REFERENCE, c)
    g, levels, dt = drive(h["x"])
    near(1/sum(dt), h["frequency_Hz"], "frequency")
    near(dt[0]/sum(dt), h["cathodic_duty"], "duty")
    near(ans["TOF"]*sum(dt), h["turnovers_per_cycle"], "cycle yield")
    near(ans["TOF"]/SUPPLY, h["N2_supply_fraction"], "supply")
    near(1000*Q*h["score"]["peak_phase_current"], h["phase_ohmic_drop_mV"], "mean drop")
    dc_ref = dc(*h["static_x"])
    for key in ("TOF", "FE", "eta", "power"):
        near(dc_ref[key], h["static"][key], "DC "+key)
    near(c["static_TOF"], dc_ref["TOF"], "static reference")
    near(h["gain"], ans["TOF"]/dc_ref["TOF"], "gain")
    near(c["gain"], h["gain"], "certificate ratio")
    return ans


def adversaries(r):
    def set_item(container, key, scale):
        container[key] *= scale

    def slope(c):
        # Preserve each kf/kb and change only the barrier response.
        for ph in c["phases"]:
            a = exp(-.17*ph["delta_G_RT"][1])
            for k in ("kf", "kb"):
                ph[k][1] *= a

    def off_line(c):
        c["step_energy"][0] += .02
        c["step_energy"][1] -= .02

    def hide(c):
        c["claims"]["cap"] = 0.

    tests = {
        "loop energy": lambda c: set_item(c["step_energy"], 2, 1.02),
        "adsorption scaling": off_line,
        "detailed balance": lambda c: set_item(c["phases"][0]["kb"], 4, .8),
        "BEP split": slope,
        "model constants": lambda c: set_item(c["params"], "alpha", .97),
        "step sign": lambda c: set_item(c["phases"][1]["delta_G_RT"], 3, -1.),
        "phase time": lambda c: set_item(c["phases"][1], "dt", .97),
        "phase state": lambda c: set_item(c["phases"][1]["start"], 1, .95),
        "phase extents": lambda c: set_item(c["phases"][0]["flux"], 2, 1.2),
        "cap": hide,
        "FE": lambda c: set_item(c["claims"], "FE", 1.01),
        "power": lambda c: set_item(c["claims"], "power", .98),
        "static reference": lambda c: set_item(c, "static_TOF", .9),
        "certificate ratio": lambda c: set_item(c, "gain", 2.),
    }
    caught = []
    for law, mutate in tests.items():
        bad = copy.deepcopy(r)
        mutate(bad["certificate"])
        bad["headline"]["score"] = bad["certificate"]["claims"]
        try:
            certificate(bad)
        except Failure as error:
            check(str(error).startswith(law), f"incidental rejection {law}: {error}")
            caught.append(law)
        else:
            raise Failure("missed control "+law)
    return caught


def rings(r):
    # Explicit actuator work from jumps of bound-state energies at fixed occupancy.
    records = []
    for c in r["cycles"]:
        alpha, delta = c["alpha"], c["delta_RT"]
        for knob in ("binding", "potential"):
            x = c[knob]["x"]
            _, _, dt = drive(x)
            levels = [x[2]]*2 if knob == "binding" else x[1:3]
            g = x[:2] if knob == "binding" else [x[0]]*2
            states = [(0, b, alpha*b+delta) for b in g]
            energies = [[b+u, d-b+u, -d] for (_, b, d), u in zip(states, levels)]
            pairs = [[((-dec(a)/2).exp(), (dec(a)/2).exp()) for a in row] for row in energies]
            start, flux, _ = periodic([(0, 1), (1, 2), (2, 0)], pairs, dt)
            j = fsum(t[0] for t in flux)
            heat = -fsum(t*e for row, s in zip(flux, energies) for t, e in zip(row, s))
            act = fsum(p*(b-a) for i in range(2) for p, a, b in zip(start[i], states[i-1], states[i]))/sum(dt)
            electric = -fsum(u*(v[0]+v[1]) for u, v in zip(levels, flux))
            near(heat, act+electric, "actuator work")
            near(heat/j, c[knob]["dissipation"], "ring heat")
            check(j >= c["rate"]*(1-1e-7), "ring target")
            for row, u in zip(energies, levels):
                near(fsum(row), 2*u, "ring cycle")
            records.append(dict(alpha=alpha, offset=delta, knob=knob, J=j,
                                binding_work_per_turn=act/j, electric_per_turn=electric/j, heat_per_turn=heat/j))
    return records


def branches(r):
    for row in r["pairs"]:
        g, h, a = row["x"][:3]
        shift = row["shift_eV"]
        expd = rate_law(g, 0., REFERENCE)[0]+rate_law(h, 0., {**REFERENCE, "delta": .6+shift})[0]
        expd.append(1.3*(h-g)+shift)
        check(dist(expd, row["step_energy"]) < 1e-8, "pair energies")
        o = row["orbit"]
        levels, dt = ([row["x"][3]], [1.]) if row["mode"] == "static" else drive([g, *row["x"][3:]])[1:]
        check(dist(levels, o["U"]) < 1e-8 and dist(dt, o["dt"]) < 1e-8, "pair waveform")
        for u, s in zip(levels, o["start"], strict=True):
            near(sum(s[:4]), a, "A sites")
            near(sum(s[4:]), 1-a, "B sites")
            check(min(s) >= 0, "site fractions")
            e = [z+u*n for z, n in zip(row["step_energy"], REFERENCE["z"]*2+[0])]
            near(sum(e[:2])+e[-1]-sum(e[5:7]), 0, "hop closure", abs_tol=1.e-9)
            near(sum(e[:2])+e[-1]+e[7], 6*(u-EQ), "combined N path")
        near(row["ratio"], row["score"]["TOF"]/row["best_single_site_TOF"], "pair ratio")
        if row["mode"] == "pulsed":
            check(g == h and shift == 0, "identical-site reduction")
            for s, ph in zip(o["start"], r["certificate"]["phases"], strict=True):
                check(dist(s, [p*share for share in (a, 1-a) for p in ph["start"]]) < 2.e-8, "pair symmetry")
            for name in ("TOF", "FE", "eta", "dissipation", "cap", "power"):
                near(row["score"][name], r["headline"]["score"][name], "identical pair "+name)
        else:
            y = o["start"][0]
            rates = []
            for b in (0, 4):
                for k, (i, j) in enumerate(((0, 1), (1, 2), (2, 0), (0, 3), (3, 0))):
                    x = (expd[b//4*5+k]+u*REFERENCE["z"][k])/RT
                    rates.append(REFERENCE["k"][k]*exp(-REFERENCE["beta"][k]*x)*(y[b+i]-exp(x)*y[b+j]))
            hop = 1e6*(exp(-expd[-1]/(2*RT))*y[2]*y[4]-exp(expd[-1]/(2*RT))*y[0]*y[6])
            for i, sign in ((0, 1), (5, -1)):
                near(rates[i], rates[i+1], "site N", abs_tol=1e-7)
                near(rates[i+1], rates[i+2]+sign*hop, "site hop", abs_tol=1e-7)
                near(rates[i+3], rates[i+4], "site H", abs_tol=1e-7)
            j, gas = rates[2]+rates[7], rates[4]+rates[9]
            near(j, row["score"]["TOF"], "pair TOF")
            near(3*j/(3*j+gas), row["score"]["FE"], "pair FE")
            near(GIBBS*j/((VA-u)*(6*j+2*gas)), row["score"]["eta"], "pair efficiency")


def nonlinear_dc(g, u, hh=0., hn=0., tafel=0.):
    """Solve the H balance on the site simplex after eliminating the N branch."""
    l, r = 0., 1.
    f = 100*exp(-(.3*g+.6+u)/(2*RT))
    b = 1e4/f
    for _ in range(58):
        h = (l+r)/2
        d = (-6*EQ-1.3*g-.6-hn*h+5*u)/RT
        t, z = 1000*exp(-.1*d), 1000*exp(.9*d)
        rev = 1000*exp((g+hn*h)/RT)
        j = 1000*(-math.expm1(6*(u-EQ)/RT))/(1+rev/f*(1+b/t))
        nh = (j+z)/t
        ads = (j+b*nh)/f
        free = (1-h)/(1+nh+ads)
        gh = .6*g+.1+hh*h+hn*(1-h-free)
        hv, hy = (gh+u)/(2*RT), (u-gh)/(2*RT)
        volmer = 1000*(free*exp(-hv)-h*exp(hv))
        hey = 10*(h*exp(-hy)-free*exp(hy))
        gas = hey+tafel*(exp(gh/RT)*h*h-exp(-gh/RT)*free*free)
        if volmer+hey > 2*gas:
            l = h
        else:
            r = h
    rate = j*free
    return rate, GIBBS*rate/((6*rate+2*gas)*(VA-u)), [free, nh*free, h]


def nonlinear_reference(v, kw):
    g, u = v["static_x"]
    j, eta, state = nonlinear_dc(g, u, **kw)
    near(j, v["static"]["TOF"], "nonlinear static rate")
    near(eta, v["static"]["eta"], "nonlinear static eta")
    check(max(map(abs, Cell(g, **kw).eval(state, u)[0])) < 1e-8, "nonlinear static residual")
    # For each sampled descriptor, locate a crossing of the efficiency constraint.
    def edge(g):
        l, h = -.5, 0.
        for _ in range(30):
            u = (l+h)/2
            if nonlinear_dc(g, u, **kw)[1] >= .5:
                h = u
            else:
                l = u
        j, efficiency, _ = nonlinear_dc(g, h, **kw)
        return dict(G=g, U=h, TOF=j, eta=efficiency)
    best = max((edge(-i*.01) for i in range(10, 111)), key=lambda s: s["TOF"])
    for step in (.001, .0001, .00001):
        best = max((edge(best["G"]+step*i) for i in range(-10, 11)), key=lambda s: s["TOF"])
    return best


def sampled(cell, levels, dt, y, coarse=1):
    a = cell.shoot(levels, dt, y, coarse)
    b = cell.shoot(levels, dt, a["states"][0], 2*coarse)
    b["relative_TOF_change"] = abs(a["TOF"]/b["TOF"]-1)
    b["absolute_eta_change"] = abs(a["eta"]-b["eta"])
    b["phase_start_change"] = max(dist(s, t) for s, t in zip(a["states"], b["states"]))
    b["refinement"] = 2*coarse
    check(b["relative_TOF_change"] < 3e-5 and b["absolute_eta_change"] < 3e-5, "mesh sensitivity")
    return b


def tangent_check(cell, levels, dt, s):
    y = s["states"][0]
    n = len(y)
    # A feasible direction excites vacancy, intermediate, H and circuit coordinates.
    direction = [1.e-6, 1.e-9, 3.e-4, .001, .01][:n]
    _, m, *_ = cell.period(y, levels, dt, 2, False)
    exact = [sum(a*b for a, b in zip(row, direction)) for row in m]
    ends = [cell.period([a+i*b for a, b in zip(y, direction)], levels, dt, 2, False)[0] for i in (-.01,.01)]
    diff = [(b-a)/.02 for a, b in zip(*ends)]
    error = dist(diff, exact)/max(map(abs, exact))
    check(error < 1.e-5, f"linearized flow {error}")
    return error


def scan(job):
    g, kw, levels, dt, y, dc_best, profile, circuit, film, cap, amp, frequencies = job
    table = []
    freq0 = 1/sum(dt)
    mean = sum(u*t for u, t in zip(levels, dt))/sum(dt)
    cell = Cell(g, resistance=circuit, film=film, cap=cap, **kw)
    u = [mean+amp*(v-mean) for v in levels]
    seed = y+([u[-1], .94] if circuit else [])
    for f in frequencies:
        t = [v/sum(dt)/f for v in dt]
        s = sampled(cell, u, t, seed, 2 if f == freq0 or f == .01 else 1)
        seed = s["states"][0]
        if f == freq0 and amp == 1. and cap == 20. and circuit:
            s["tangent_relative_error"] = tangent_check(cell, u, t, s)
        s.update(profile=profile, amplitude_ratio=amp, f_Hz=f, C_dl=cap,
                 levels=u, rate_ratio=s["TOF"]/dc_best["TOF"])
        table.append(s)
    return table


def sweeps(r):
    jobs = []
    out, table, refs = {}, [], {}
    models = [("base", r["headline"], {}), ("Frumkin", r["variants"][-1], dict(hh=.2, hn=.1)),
              ("Tafel", r["variants"][-2], dict(tafel=10000))]
    for name, v, kw in models:
        g, levels, dt = drive(v["x"])
        dc_best = nonlinear_reference(v, kw) if kw else dc(*v["static_x"])
        refs[name] = dc_best
        check(dc_best["eta"] > .5-1e-9, "static target")
        orbit = v["orbit"]["start"] if kw else [s["start"] for s in r["certificate"]["phases"]]
        y = [orbit[0][i] for i in (0, 2, 3)]
        cell = Cell(g, **kw)
        s = sampled(cell, levels, dt, y, 2)
        for key, label in (("TOF", "TOF"), ("phase_FE", "FE"), ("phase_eta", "eta"), ("reaction_heat", "dissipation")):
            near(s[key], v["score"][label], name+" "+key)
        for a, b in zip(s["states"], orbit, strict=True):
            check(dist(a, [b[i] for i in (0, 2, 3)]) < 1.e-8, "phase replay")
        s["tangent_relative_error"] = tangent_check(cell, levels, dt, s)
        out[name] = s
        mean = sum(u*t for u, t in zip(levels, dt))/sum(dt)
        j_linear, eta_linear, stationary = nonlinear_dc(g, mean, **kw)
        # In a stable first-order expansion with zero-mean input the mean
        # perturbation vanishes. Test its small-amplitude limit independently.
        small = [mean+.0001*(u-mean) for u in levels]
        probe = cell.shoot(small, dt, stationary, 2)
        near(probe["TOF"], j_linear, "small amplitude", rel=1.e-5)
        s.update(mean_voltage=mean, first_order_TOF=j_linear, small_signal_TOF=probe["TOF"],
                 static_at_mean_eta=eta_linear)
        if name == "Tafel":
            continue
        if not kw:
            out["RC"] = sampled(Cell(g, resistance=1.), levels, dt, y+[levels[-1]], 2)
        freq0 = 1/sum(dt)
        for profile, circuit, film, cap, amps, frequencies in (
            [("Frumkin", 0., False, 20., (.5, 1.), (freq0, .01, 1., 10., 1000., 1e4, 1e6)),
             ("Frumkin_RC_film", 1., True, 20., (.9, 1.), (freq0,))]
            if kw else
            [("RC_film", 1., True, 20., (1., .97), (freq0, .01, 1., 10., 1000., 1e4, 1e6)),
             ("cap_test", 1., True, 10., (1.,), (freq0,)),
             ("cap_test", 1., True, 60., (1.,), (freq0,))]):
            for amp in amps:
                jobs.append((g, kw, levels, dt, y, dc_best, profile, circuit, film, cap, amp, frequencies))
    # Each frequency scan uses its own continuation state. Return them in
    # submission order regardless of which CPU finished first.
    with ProcessPoolExecutor(max_workers=3, mp_context=multiprocessing.get_context("fork")) as pool:
        for batch in pool.map(scan, jobs):
            table.extend(batch)
    base, reduced = [v for v in table if v["profile"] == "RC_film" and v["f_Hz"] == 1/sum(drive(r["headline"]["x"])[2])]
    compare = power_match(reduced["power"])
    check(base["eta"] < .5 < reduced["eta"] and reduced["TOF"] > compare["exclusion"]["excluded_TOF"],
          "circuit counterexample")
    compare["pulse_ratio_to_witness"] = reduced["TOF"]/compare["witness"]["TOF"]
    return dict(reference=refs, detailed=out, sweep=table, reduced_span_budget=compare)


def statics(r):
    h = r["headline"]
    g, u = h["static_x"]
    target = dc(g, u)
    feasible = dc(g, u+1.e-10)
    check(feasible["eta"] >= .5, "rounded static feasibility")
    equal = dc(*h["same_rate_static_x"])
    near(equal["eta"], h["static_eta_at_same_TOF"], "matched rate")
    x = h["score"]
    check(equal["TOF"] >= x["TOF"]*(1-1e-9), "same output")
    compare = power_match(x["power"])
    return dict(DC=target, feasible=feasible, equal_output=equal, equal_power=compare,
                fixed_wave_cap_at_half=20*(GIBBS*x["TOF"]/.5-x["power"]+x["cap"])/x["cap"],
                matched_gain=x["TOF"]/compare["witness"]["TOF"],
                equal_output_exclusion=exclude(x["TOF"], .02691),
                eta_half_exclusion=exclude(.00054136, .5),
                unrestricted=dc(.253, -1.6), unrestricted_exclusion=exclude(991.59, 0.),
                by_target=[exclude(v["static"]["TOF"]*1.0005, v["eta_target"]) for v in r["frontier"][::2]])


def audit(r):
    check([len(r[k]) for k in ("frontier", "waves", "variants", "pairs", "cycles", "split_lines")]
          == [10, 10, 19, 3, 8, 4], "incomplete scan")
    check(r["headline"] == r["frontier"][5], "headline mismatch")
    with localcontext() as ctx:
        ctx.prec = 72
        result = dict(linear=certificate(r), controls=adversaries(r), static=statics(r), rings=rings(r))
        branches(r)
        waves, fastest = [], 0.
        attempt = RT/4.135667696e-15
        for v in r["frontier"]+r["waves"]+r["variants"][:-2]:
            p = {**REFERENCE, **v.get("changes", {})}
            for u in waveform(v)[0]:
                fastest = max(fastest, max(float(max(pair)) for pair in rate_law(v["x"][0], u, p)[1]))
            ans = replay(v, p)
            if v.get("kind", 0) >= 2:
                waves.append(dict(wave=v["wave"], account=v["account"], coarse=ans,
                                  twice=replay(v, p, res=48), fourfold=replay(v, p, res=96)))
        result["ramp_refinement"] = waves
        result["Eyring_screen"] = dict(attempt_per_s=attempt, largest_linear_design_rate=fastest,
                                       minimum_apparent_barrier_eV=RT*log(attempt/fastest))
        result["limits"] = dict(f_c_Hz=1/(2*pi*REFERENCE["Rs"]*REFERENCE["C_dl"]*1e-6),
                                supply_per_site_s=SUPPLY,
                                above_supply=[(v["account"], v["eta_target"]) for v in r["frontier"]
                                              if v["score"]["TOF"] > SUPPLY])
        result.update(sweeps(r))
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("results")
    ap.add_argument("--out")
    args = ap.parse_args()
    with open(args.results, encoding="utf-8") as f:
        result = audit(json.load(f))
    if args.out:
        with open(args.out, "w", encoding="utf-8") as f:
            json.dump(result, f, allow_nan=False, sort_keys=True, indent=1)
            f.write("\n")
    rows = result["sweep"]
    print("Independent audit passed, %d controls rejected, %d sweep points, max gap %.3g" %
          (len(result["controls"]), len(rows), max(s["closure"] for s in rows)))


if __name__ == "__main__":
    main()
