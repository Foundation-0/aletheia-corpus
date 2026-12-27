#!/usr/bin/env python3
"""Read data only. Independent NaCl, counterflow shooting, batch and exergy audit.

Usage: python r2_adversarial_audit.py [directory-with-results] [report.json]
The immutable design inputs are read beside this script. See README for references.
"""
from concurrent.futures import ProcessPoolExecutor
from copy import deepcopy
from dataclasses import dataclass
import importlib.util
import json
import math
import os
from pathlib import Path
import sys

if __name__ == '__main__' and importlib.util.find_spec('scipy') is None:
    alt = Path.home()/'.venvs'/'aletheia-gpu'/'bin'/'python3'
    if not alt.is_file() or Path(sys.executable) == alt:
        raise SystemExit('Install scipy and numpy in the active Python environment.')
    os.execv(alt, [str(alt), '-I', '-B', *(['-O']*sys.flags.optimize), *sys.argv])

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.interpolate import make_interp_spline
from scipy.optimize import brentq, root

HERE = Path(__file__).resolve().parent
R = 8.314462618
T = 298.15
MW = .01801528
NU = .00001807 / MW
VS = .000020
MS = .058443
KWH = 3600000.
BAR = 100000.
LIMIT = 14.
PM = (.0765, .2664, .00127, 0.)
# Archer (1992) evaluated at 298.15 K, Clegg, Rard and Miller, Table 3.
# Their C values multiply 2m² for a 1:1 electrolyte.
ARCHER = (.080634, .263098, 2*.0002624, -2*.010052)
LAYERS = ('water', 'salt_back_diffusion', 'ecp_feed', 'icp_support', 'ecp_sweep')
NOMINAL = dict(A_lmh_bar=1.5, B_lmh=.1, S_um=400., km=.000022, D=1.5e-9,
               u=.08, h=.0008, dpdz=3460., eta_p=.85, eta_erd=.96, Pmax=75*BAR,
               mvr_dT=4., mvr_eta=.75, mvr_T=373.15, mvr_h=2257000., mvr_U=2500.)


class Violation(ValueError):
    """A named, testable failure of a physical or numerical check."""


def require(ok, reason):
    if not ok:
        raise Violation(reason)


def close(a, b, tol, reason):
    require(np.all(np.abs(np.asarray(a)-b) <= tol), reason)


def read(p):
    def invalid(v):
        raise Violation('nonfinite JSON ' + v)
    return json.loads(p.read_text(), parse_constant=invalid)


def mol(c):
    return NU / (1/c - VS)


def concentration(m):
    return 1 / (NU/m + VS)


def volume(flow):
    return np.dot(flow, [NU, VS])


def salinity(flow):
    return MS*flow[1]/volume(flow)


def excess(m, coeff=PM):
    b0, b1, c0, c1 = coeff
    z = np.sqrt(m)
    return m*(b0+b1*np.exp(-2*z) + m*(c0+c1*np.exp(-2.5*z))) - .3915/(1/z+1.2)


def gd(m, coeff=PM):
    # Integrate Gibbs-Duhem from infinite dilution after u = sqrt(m).
    v = quad(lambda u: 2*excess(u*u, coeff)/u, 0, math.sqrt(m),
             epsabs=2e-14, epsrel=2e-14)[0]
    return v + excess(m, coeff)


def mu(m, temp=T):
    # Analytic primitive of (phi-1)/m, checked against gd on the whole grid.
    z = np.sqrt(m)
    integral = (-.6525*np.log1p(1.2*z) + PM[0]*m + PM[2]*m*m/2
                + PM[1]/2*(1-(1+2*z)*np.exp(-2*z)))
    return 2*R*temp*(np.log(m) + excess(m) + integral)


def osm(m, temp=T):
    return 2*R*temp*m*(1+excess(m))/NU


def free(flow, temp=T):
    w, n = flow
    m = n/w
    return n*mu(m, temp) - w*NU*osm(m, temp)


def phase(m):
    # 25 C reference-state PHREEQC equilibrium screens (dimensionless activities).
    return (mu(m)/(R*T*math.log(10))-1.57,
            10**(-4.58)*np.exp(4*MW*m*(1+excess(m))))


def scale(m, ca_so4=0.):
    si, ceiling = phase(m)
    require(np.max(si) < 0., 'halite')
    require(np.all((0 <= ca_so4) & (ca_so4 <= ceiling)), 'gypsum')


def path_work(m0, m1, coeff):
    # Unit mass of feed water. Integrate over water remaining.
    r = 1-m0/m1
    val = quad(lambda w: 1/w*(1+excess(m0/w, coeff)), 1-r, 1,
               epsabs=1e-13, epsrel=1e-13)[0]
    return val*2*R*T*m0/(r*NU*KWH)


def thermodynamics(probe, theory):
    close(probe['parameters'], [.3915, 1.2, *PM[:3]], 1e-14, 'Pitzer parameters')
    rows = np.asarray(probe['rows'])
    require(rows.shape == (250, 7), 'thermo coverage')
    gl = np.arange(1, 251)
    m = mol(gl/MS)
    lga = np.array([gd(v) for v in m])
    lg2 = np.array([gd(v, ARCHER) for v in m])
    phi = 1+excess(m)
    alt = 1+excess(m, ARCHER)
    aw = np.exp(-2*MW*m*phi)
    pressure = -R*T*np.log(aw)/(MW*NU)
    potential = 2*R*T*(np.log(m)+lga)
    values = np.column_stack((gl, m, phi, np.exp(lga), pressure, potential,
                              m*potential - NU*pressure))
    err = np.max(abs(rows-values)/np.maximum(1, abs(values)), axis=0)
    require(max(err) < 2e-12, 'thermodynamic grid')
    close(mu(m), potential, 5e-10, 'Gibbs-Duhem integration')
    # Published reference-standard points, Tables 1 and 2, rounded coefficients.
    anchors = np.array([.50136, 1.04277, 1.95199, 2.94922, 3.78456])
    close(1+excess(anchors, ARCHER), [.92185, .93891, .98413, 1.04535, 1.10240],
          .00003, 'Archer normalization')
    deviation = [max(abs(phi/alt-1)), max(abs(np.expm1(lga-lg2))),
                 max(abs(aw/np.exp(-2*MW*m*alt)-1))]
    first, last = m[34], m[-1]
    recovery = 1-first/last
    w = path_work(first, last, PM)
    wa = path_work(first, last, ARCHER)
    close(w, theory['wmin']['pitzer_kwh_m3'], 1e-11, 'pure water work')
    close(w, (free([1-recovery, first])-free([1, first]))/(NU*KWH*recovery),
          1e-11, 'Gibbs vs path')
    close(recovery, theory['wmin']['water_recovery'], 1e-12, 'recovery')
    offset = 2257000*4/(373.15*NU*BAR)
    close(offset, theory['thresholds']['Pi_dT_bar'], 1e-10, 'thermal offset')
    for g in (150, 250):
        data = theory['thresholds'][f'{g} g/L']
        pf = pressure[g-1]/BAR
        critical = 1.1*.75*pf/(.85*(pf+offset))
        close(critical, data['eps_c'], 1e-12, 'MVR crossover')
        for j in (1, 2, 3):
            def surplus(s):
                # Maximum bulk lift at the prescribed flux minus break-even lift.
                ps = (pf*math.exp(j/KWH/.000022) + j/1.5 - 75)*math.exp(
                    (1/.000022+s*1e-6/1.5e-9)*j/KWH)
                return pf-ps-75*critical
            s = brentq(surplus, 0, 5000)
            close(s, data[f'S_cross_um_at_{j}LMH'], 1e-8, 'ICP inversion')
    scale(m)
    require(max(deviation) < .01, 'reference curve deviation exceeds 1 percent')
    return dict(points=len(m), max_scaled_errors=dict(zip(
                    ('g_L','m','phi','gamma','pi','mu_s','G'), err.tolist())), pure_kWh_m3=w,
                water_recovery=recovery, thermal_offset_bar=offset,
                archer=dict(parameters_in_phi=ARCHER, pure_kWh_m3=wa,
                            max_relative_phi_and_pi=deviation[0], max_relative_gamma=deviation[1],
                            max_relative_aw=deviation[2], within_0p1_percent=bool(max(deviation)<.001)),
                states=[dict(g_L=int(gl[i]), m=m[i], aw=aw[i], gamma=np.exp(lga[i]),
                             pi_bar=pressure[i]/BAR, archer_pi_bar=alt[i]*pressure[i]/phi[i]/BAR,
                             halite_SI=phase(m[i])[0], max_Ca_SO4_activity_product=phase(m[i])[1])
                        for i in (34, 69, 149, 199, 249)],
                estimated_halite_m=brentq(lambda x: phase(x)[0], 5.5, 6.5))


@dataclass(frozen=True)
class Conditions:
    temp: float = T
    support: float = 400.
    salt: float = .1
    pump: float = .85
    water: float = 1.5
    film: float = .000022
    legacy: bool = False

    @property
    def resistance(self):
        return self.support*1e-6/1.5e-9


FRICTION = 3460*.08*.0008/2
FEED = mol(35/MS)
TARGET = mol(250/MS)


def local(p, f, s, dp, j, salt):
    """Reconstruct the three interfaces from measured fluxes. SI fluxes."""
    require(np.all(j > 0) and np.all(salt > 0), 'nonpositive flux')
    q = salt/j
    cf = concentration(f)
    fw = mol(cf + (cf-q)*np.expm1(j/p.film))
    if s is None:
        inner = mol(q) if p.legacy else q*NU
    else:
        cs = concentration(s)
        x = mol(cs + (cs-q)*np.expm1(-j/p.film))
        inner = mol(q + (concentration(x)-q)*np.exp(-j*p.resistance))
        require(np.all((q < cs) & (inner <= x) & (x <= s)), 'ICP orientation')
    require(np.all((fw >= f) & (fw > inner)), 'feed orientation')
    scale(fw)
    highest = np.max(fw)
    if s is not None:
        scale(s)
        highest = max(highest, np.max(s))
    def pi(v):
        return osm(v, p.temp)
    def u(v):
        return mu(v, p.temp)
    def layer(a, b):
        return j*(pi(a)-pi(b)) - salt*(u(a)-u(b))
    # Use pressure and salt-force residuals separately.
    water_error = abs((dp-pi(fw)+pi(inner))*p.water/(BAR*KWH*j)-1)
    salt_error = abs((concentration(fw)-concentration(inner))*p.salt/(KWH*salt)-1)
    require(np.max(water_error) < 2e-8, 'water transport')
    require(np.max(salt_error) < 2e-8, 'salt transport')
    zero = j*0
    terms = np.array([j*j*BAR*KWH/p.water, salt*(VS*dp+u(fw)-u(inner)), layer(fw, f),
                      zero if s is None else layer(x, inner), zero if s is None else layer(s, x)])
    require(terms.min() >= -1e-12, 'local entropy')
    receiving = s if s is not None else q*NU
    # Legacy RO used c_i=q, but the emerging water stream has m=NU*q.
    # Account for this finite partial-volume distinction explicitly.
    stream_force = dp*(j+VS*salt)-layer(f, receiving)
    correction = zero if s is not None else layer(inner, receiving)
    close(terms.sum(axis=0)-correction, stream_force, 1e-9, 'local force closure')
    return terms, correction, [np.max(water_error), np.max(salt_error), highest,
                               np.min(stream_force)]


def flux(p, f, sweep, pressure):
    """Scalar bracketed solve in LMH for the countercurrent boundary problem."""
    cf, cs = concentration(f), concentration(sweep)
    def trial(v):
        e = math.expm1(v/(KWH*p.film))
        d = math.expm1(-v*(p.resistance+1/p.film)/KWH)
        q = (cf-cs+e*cf-d*cs)/(v/p.salt+e-d)
        a, b = mol(cf+e*(cf-q)), mol(cs+d*(cs-q))
        if min(a, b) <= 0:
            raise Violation('invalid interface')
        return v*BAR/p.water + osm(a, p.temp)-osm(b, p.temp)-pressure, q
    # Bracket outward from a small positive flux without crossing a volume pole.
    low = .000001
    if trial(low)[0] >= 0:
        raise Violation('counterflow pinch')
    high = 2.
    while trial(high)[0] < 0 and high < 80:
        high *= 2
    require(trial(high)[0] > 0, 'flux bracket')
    v = brentq(lambda x: trial(x)[0], low, high, xtol=1e-13)
    return v/KWH, v*trial(v)[1]/KWH


def integrate(fun, interval, y):
    out = solve_ivp(fun, (0., interval), y, method='DOP853', dense_output=True,
                    atol=2e-13, rtol=4e-11)
    require(out.success, 'adaptive integration')
    return out.sol


def quadrature(x, values):
    return make_interp_spline(x, np.asarray(values).T, k=5).integrate(x[0], x[-1])


def section(p, start, end, inlet, taps, head):
    """Shoot for feed inlet and sweep outlet pressure in log-molality.

    The two mass-flow differences are conserved between taps. Integrate log
    water flow and two pressures. Area and all losses use separate quadrature.
    """
    def shoot(guess, save=False):
        w, n = start
        sweep = inlet
        a, b = guess
        segments = []
        operations = []
        for target, addition in sorted(taps, reverse=True)+[(end, 0.)]:
            origin = n/w
            offset = np.array([w, n])-sweep
            def rhs(t, state, high=origin, diff=offset):
                logw, ph, pl = state
                mass = math.exp(logw)
                mf = high*math.exp(-t)
                ms = (mass*mf-diff[1])/(mass-diff[0])
                require(0 < ms <= mf, 'sweep composition')
                j, js = flux(p, mf, ms, (ph-pl)*BAR)
                slope = 1/(1-NU*js/(mf*j))
                require(slope > 0, 'no concentration gain')
                dz = FRICTION/BAR*mass*slope*NU/j
                return [slope, dz/(mass*(NU+VS*mf)), -dz/((mass-diff[0])*(NU+VS*ms))]
            span = math.log(origin/target)
            require(span > 0, 'section order')
            curve = integrate(rhs, span, [math.log(w), a, b])
            if save:
                segments.append((origin, span, offset, curve))
            z, a, b = curve(span)
            w = math.exp(z)
            n = w*target
            sweep = np.array([w, n])-offset
            if addition:
                operations.append((addition*(NU+VS*target), a))
                w += addition
                n = w*target
        if save:
            return np.array([w, n]), sweep, segments, operations
        return [a-head, b]

    solution = root(shoot, [head-1., 1.], tol=1e-10)
    require(max(abs(solution.fun)) < 2e-8, 'pressure boundary')
    return (*shoot(solution.x, True), *solution.x)


def column_segment(p, segment, samples):
    """Quadrature over an independently reconstructed dense trajectory."""
    high, span, offset, curve = segment
    t = np.linspace(0., span, 193)
    logw, ph, pl = curve(t)
    f = high*np.exp(-t)
    w = np.exp(logw)
    s = (f*w-offset[1])/(w-offset[0])
    dp = (ph-pl)*BAR
    j, js = np.array([flux(p, a, b, c) for a, b, c in zip(f, s, dp)]).T
    terms, _, checks = local(p, f, s, dp, j, js)
    weight = w*NU/(j-NU*js/f)
    values = np.vstack([np.ones_like(j), j, js, terms, dp*(j+VS*js)])*weight
    sums = quadrature(t, values)
    area, jw, ns = sums[:3]
    delta = np.array([w[-1]-w[0], f[-1]*w[-1]-f[0]*w[0]])
    close([jw/NU, ns], delta, 2e-8, 'segment quadrature')
    def balance(i):
        feed = np.array([w[i], f[i]*w[i]])
        rec = feed-offset
        return np.array([free(feed, p.temp)-free(rec, p.temp),
                         BAR*(ph[i]*volume(feed)-pl[i]*volume(rec))])
    gain, used = balance(0)-balance(-1)
    friction = 2*area*FRICTION
    require(abs(used+sums[-1]+friction) < 5e-5 and
            abs(gain+sum(sums[3:8])-sums[-1]) < 5e-5, 'segment energy')
    detail = dict(area=area, water_kg_s=jw/NU, salt_mol_s=ns, gibbs_W=gain,
                  hydraulic_W=-used, friction_W=friction, entropy_W_K=sum(sums[3:8])/p.temp,
                  peak_m=checks[2], min_force_W_m2=checks[3])
    if samples is not None:
        m = np.array(samples)[:, 0]
        x = np.log(high/m)
        close(x[[0, -1]], [0., span], (3e-6 if p.legacy else 3e-8), 'segment endpoints')
        lw, h, l = curve(x)
        ar = make_interp_spline(t, weight, k=5).antiderivative()
        detail['trace'] = np.column_stack([np.exp(lw), ar(x)-ar(0.), h*BAR, l*BAR])
        detail['offset'] = offset
    return sums, detail


def axial(p, m, pin, nominal, audit=True):
    """Parallel axial trajectories per square metre. Fixed recirculation.

    Solve the local RO condition with a vector secant iteration. The nozzle
    inlet pressure is in bar and film concentrations are in mol/m³.
    """
    rate = 10*nominal/KWH
    initial = rate/(NU+VS*m)
    diagnostics = [0., 0., 0., math.inf]

    def rhs(_, flat):
        w, n, pressure = flat.reshape(-1, len(m))[:3]
        mf = n/w
        c = concentration(mf)

        def residual(v):
            factor = np.exp(v/(p.film*KWH))
            ratio = c/(1+v/(p.salt*factor))
            if not p.legacy:
                # One Newton correction of the no-volume approximation, then refine.
                for _ in range(2):
                    vrel = 1+VS*ratio
                    residual_q = (v/p.salt+factor-1)*ratio+ratio/vrel-c*factor
                    ratio -= residual_q/(v/p.salt+factor-1+1/vrel**2)
            surface = c*factor + (1-factor)*ratio
            permeate = mol(ratio) if p.legacy else NU*ratio
            return v/p.water+(osm(mol(surface), p.temp)-osm(permeate, p.temp))/BAR-pressure, ratio
        v = np.maximum(.25, p.water*(pressure-osm(mf, p.temp)/BAR)*.6)
        a = v*.98
        last = residual(a)[0]
        for _ in range(30):
            err, q = residual(v)
            if np.max(abs(err)) < 2e-11:
                break
            active = abs(err) > 2e-11
            step = np.divide(err*(v-a), err-last, out=np.zeros_like(v), where=active & (last != err))
            last, a, v = err, v, np.maximum(v*.2, v-step)
        else:
            raise Violation('axial flux iteration')
        j = v/KWH
        js = j*q
        if not audit:
            return np.vstack([-j/NU, -js, -FRICTION/BAR/(w*NU+n*VS)]).ravel()
        layers, correction, bounds = local(p, mf, None, pressure*BAR, j, js)
        for i, val in enumerate(bounds):
            diagnostics[i] = (min if i == 3 else max)(diagnostics[i], val)
        return np.vstack([-j/NU, -js, -FRICTION/BAR/(w*NU+n*VS), layers[:3],
                          free([j/NU, js], p.temp), correction]).ravel()
    # Scale mass coordinates by requiring small absolute errors for the small flows.
    initial_state = np.vstack([initial, m*initial, pin, np.zeros((5 if audit else 0, len(m)))])
    out = solve_ivp(rhs, (0, 1), initial_state.ravel(), method='DOP853',
                    rtol=1e-10, atol=1e-15, first_step=.2)
    require(out.success, 'axial integration')
    if not audit:
        return initial-out.y[:len(m), -1]
    w, n, pout, visc, salt, ecp, product, corr = out.y[:, -1].reshape(initial_state.shape)
    dw, dn = initial-w, m*initial-n
    # Differential mixing of the return into a well-stirred tank.
    mix = free([w, n], p.temp) + w*NU*osm(m, p.temp)-n*mu(m, p.temp)
    hyd = BAR*((pin-pout)*rate+pout*(dw*NU+dn*VS))
    require(np.min(mix) >= -1e-11, 'tank entropy')
    return np.array([dw, dn, pin, pout, visc, salt, ecp, mix, product, hyd, corr]), diagnostics


def batch(p, design, discharge, returns, samples):
    """Solve a full batch in log concentration, including pressure clipping,
    retained liquid, matched injections and composition of the starting tank."""
    nominal = design['j']
    top = discharge[1]/discharge[0]
    heel = discharge*design['hold']
    low = min([FEED]+[s[1]/s[0] for s in returns])*.98
    def cap(m):
        return axial(p, np.array([m]), np.array([75.]), nominal, False)[0]*NU*KWH-nominal
    knee = brentq(cap, low, top, xtol=1e-12)
    curves = []
    diag = [0., 0., 0., math.inf]
    for high, bottom, clipped in [(top, knee, True), (knee, low, False)]:
        t = np.linspace(math.log(top/high), math.log(top/bottom), 129)
        f = top*np.exp(-t)
        pin = np.full_like(f, 75.)
        if not clipped:
            pin = (osm(f, p.temp)/BAR*1.14 + nominal/p.water + 2)
            old = pin+.3
            prev = axial(p, f, old, nominal, False)*NU*KWH-nominal
            for _ in range(12):
                err = axial(p, f, pin, nominal, False)*NU*KWH-nominal
                if np.max(abs(err)) < 1e-10:
                    break
                step = np.divide(err*(pin-old), err-prev, out=np.zeros_like(pin),
                                 where=(abs(err) > 1e-10) & (err != prev))
                old, prev, pin = pin, err, pin-step
            else:
                raise Violation('pressure iteration')
        require(max(pin) <= 75.00000001, 'pump pressure')
        fields, bounds = axial(p, f, pin, nominal)
        for i, val in enumerate(bounds):
            diag[i] = (min if i == 3 else max)(diag[i], val)
        weight = 1/(fields[0]-fields[1]/f)
        require(min(weight) > 0, 'batch concentration')
        log_change = make_interp_spline(t, weight*fields[0], k=5).antiderivative()
        curves.append((t, make_interp_spline(t, fields.T, k=5), log_change))
    # Locate the first blend compatible with the feed. Each jump is evaluated
    # at its own composition, with no interpolant crossing a jump or knee.
    pending = sorted(returns, key=lambda y: y[1]/y[0])
    mass = discharge[0]+heel[0]
    totals = np.zeros(12)
    traces = []
    done = False
    for t, state, change in curves:
        a = t[0]
        while a < t[-1]-1e-14:
            tap = math.log(top*pending[-1][0]/pending[-1][1]) if pending else math.inf
            b = min(t[-1], tap)
            require(b > a, 'injection timing')
            rest = sum(pending, heel)
            def water(x):
                return mass*np.exp(change(x)-change(a))
            def blend(x):
                return (top*math.exp(-x)-FEED)*water(x) - rest[1]+FEED*rest[0]
            if blend(b) <= 0:
                b = brentq(blend, a, b, xtol=1e-14)
                done = True
            x = np.linspace(a, b, 129)
            field = state(x).T
            jac = water(x)/(field[0]-field[1]*np.exp(x)/top)
            integrand = np.vstack([jac, field*jac])
            integrated = make_interp_spline(x, integrand.T, k=5).antiderivative()
            if samples is not None:
                require(len(traces) < len(samples), 'batch pieces')
                m = np.array(samples[len(traces)])[:, 0]
                coord = np.log(top/m)
                close(coord[[0, -1]], [a, b], (3e-6 if p.legacy else 3e-8), 'tank endpoints')
                wflux, salt, pin, pout = state(coord).T[:4]
                area = totals[0]+integrated(coord)[:, 0]-integrated(a)[0]
                traces.append(np.column_stack([water(coord), area, pin*BAR, pout*BAR,
                                               wflux*NU, salt, wflux]))
            totals += integrated(b)-integrated(a)
            mass = water(b)
            a = b
            if done:
                break
            if b == tap:
                mass -= pending.pop()[0]
        if done:
            break
    require(done, 'batch blend')
    tank = np.array([mass, mass*top*math.exp(-a)])
    feed = tank-rest
    mix = free(feed, p.temp)+free(heel, p.temp)+sum(free(y, p.temp) for y in pending)-free(tank, p.temp)
    require(mix >= -1e-9, 'initial mixing')
    close(totals[1:3], tank+sum(returns, np.zeros(2))-sum(pending, np.zeros(2))-discharge-heel,
          3e-9, 'batch quadrature')
    return feed, totals, mix, traces, diag


def resolve(design, p, modules=None):
    """Size a tapered train from the specified product duty and matched splits."""
    dist = max(0., TARGET/design['m_top']-1)
    brine = np.array([1., TARGET])
    feed = brine+[dist, 0.]
    rec = np.zeros(2)
    pending = []
    equipment = []
    column = np.zeros(9)
    segments = []
    mixing = 0.
    taps_mix = []
    previous = None
    for sec in design['sections']:
        hi = feed[1]/feed[0]
        lo = sec['m_lo']
        taps = []
        components = [rec] if rec[0] > 0 else []
        draw = 0.
        for fraction, at in sec['sweeps']:
            mass = fraction*(1+dist)
            components.append(mass*np.array([1., min(hi, at)]))
            if at >= hi-1e-9:
                draw += mass
            else:
                taps.append((at, mass))
        for k in reversed(range(len(pending))):
            at = pending[k][1]/pending[k][0]
            if lo < at < hi:
                taps.append((at, -pending.pop(k)[0]))
        inlet = sum(components, np.zeros(2))
        loss = sum(free(y, p.temp) for y in components)-free(inlet, p.temp)
        require(loss >= -1e-8, 'sweep mixing')
        taps_mix.append(loss)
        mixing += loss
        start = feed + [draw, draw*hi]
        upstream, outlet, curves, ops, h, l = section(p, start, lo, inlet, taps, sec['P'])
        if rec[0]:
            equipment.append(('pump', volume(rec), l))
        if draw:
            equipment.append(('erd', draw*(NU+VS*hi), h-l))
        for vol, pressure in ops:
            equipment.append(('erd', vol, pressure-l) if vol > 0 else ('pump', -vol, pressure))
        delta = (previous or 0.)-h
        equipment.append(('pump' if delta >= 0 else 'erd', volume(feed), abs(delta)))
        for curve in curves:
            samples = None if modules is None else modules[len(segments)]['nodes']
            sums, detail = column_segment(p, curve, samples)
            segments.append(detail)
            column += sums
        if sec['bleed']:
            pending.append(outlet*sec['bleed'])
        rec = outlet*(1-sec['bleed'])
        feed, previous = upstream, sec['P']
    if previous is not None:
        equipment.append(('pump', volume(feed), previous))
        pending.append(rec)
    samples = None if modules is None else [m['nodes'] for m in modules[len(segments):]]
    raw, total, blend, traces, bounds = batch(p, design, feed, pending, samples)
    area, out_w, out_s, _, _, visc, salt, film, back, gp, power, corr = total
    product = np.array([out_w+dist, out_s])
    close(raw-product, brine, 5e-9, 'network mass')
    u = 1/(KWH*volume(product))
    work = dict(pump=power, erd=0.)
    for kind, flow, lift in equipment:
        require(flow > 0 and lift >= 0, 'machine direction')
        work[kind] += flow*lift*BAR
    close(work['pump']-work['erd']-power, sum(v['hydraulic_W'] for v in segments),
          .0001, 'section hydraulics')
    elec = (work['pump']-.96*work['erd'])/p.pump
    level = dist*NU*osm(TARGET, 373.15)
    heat = dist*2257000*4/373.15
    mvr = (heat+level)/.75
    thermal_gain = free(brine, p.temp)-free(brine+[dist, 0.], p.temp)
    active = column[0]+area
    mean = (column[1]+out_w*NU)**2/active*BAR*KWH/p.water
    product_mix = gp-free(product, p.temp)
    require(product_mix >= -1e-8, 'permeate mixing')
    losses = dict(viscous_mean_flux=mean, overpressure_nonuniform_flux=visc+column[3]-mean,
                  salt_back_diffusion=salt+column[4], ecp_feed=film+column[5],
                  icp_support=column[6], ecp_sweep=column[7],
                  channel_friction=(2*column[0]+area)*FRICTION,
                  stream_mixing=mixing+blend+back+product_mix, pump=(1-p.pump)*elec,
                  erd=.04*work['erd'], mvr_compressor=.25*mvr, mvr_heat_transfer=heat,
                  mvr_level_and_composition=level-thermal_gain)
    gain = free(brine, p.temp)+free(product, p.temp)-free(raw, p.temp)
    sec = (elec+mvr)*u
    gap = (elec+mvr-gain)*u
    residual = gap-(sum(losses.values())-corr)*u
    require(min(losses.values()) >= -1e-9 and gap >= 0 and abs(residual) < 1e-7,
            'independent entropy balance')
    size = (column[0]+area/.95)/volume(product)/86400
    stats = dict(SEC=sec, wmin=gain*u, eta_II=gain*u/sec, permeate_gL=salinity(product),
                 membrane_area=size, within_area_limit=bool(size <= LIMIT),
                 water_recovery=product[0]/raw[0], mvr_share=dist/product[0],
                 heat_exchanger_area=dist*2257000/10000/86400/volume(product),
                 passes=(column[1]+out_w*NU)/(out_w*NU), mean_flux_LMH=(column[1]+out_w*NU)*KWH/active,
                 loss={k: v*u for k, v in losses.items()},
                 mixing_kWh_m3=dict(sweep=[v*u for v in taps_mix], start=blend*u,
                                    tank=back*u, product=product_mix*u),
                 hydraulic_input_W=work['pump'], letdown_W=work['erd'],
                 peak_membrane_m=max([bounds[2]]+[q['peak_m'] for q in segments]),
                 batch_axial_bounds=bounds, closure_kWh_m3=residual,
                 ro_volume_correction_kWh_m3=corr*u, Sgen_J_K_m3=gap*KWH/p.temp)
    return stats, (segments, traces, equipment+[('batch', power, 1/BAR)], raw, product)


def global_checks(d, frozen, legacy=False):
    s, r, ph = d['streams'], d['reported'], d['phys']
    feed, brine, prod = [np.array(s[k]) for k in 'FBP']
    for v in [feed, brine, prod]:
        require(min(v) > 0, 'stream signs')
        scale(v[1]/v[0])
    residuals = abs(feed-brine-prod)/feed
    require(residuals[0] < 1e-10, 'water balance')
    require(residuals[1] < 1e-10, 'salt balance')
    close([salinity(feed), salinity(brine)], [35., 250.], 1e-8, 'specifications')
    close(np.array(s['perm'])+[s['dist'], 0], prod, 1e-10, 'product blending')
    require(d['design'] == frozen['design'] and d['arch'] == frozen['arch'], 'design data')
    require(ph == {**NOMINAL, **frozen['phys']}, 'machine or membrane constants')
    u = 1/(KWH*volume(prod))
    minimum = (free(brine)+free(prod)-free(feed))*u
    require(r['SEC'] >= minimum > 0, 'second law')
    require(min(r['loss'].values()) >= 0, 'negative entropy')
    close(r['wmin'], minimum, 1e-10, 'Gibbs work')
    machines = dict(erd=0., pump=0., batch=0.)
    for _, kind, flow, pressure in d['hydraulic']:
        require(flow > 0 and pressure >= 0, 'machine direction')
        machines[kind] += flow*pressure
    heat = s['dist']*(NU*osm(TARGET, 373.15)+2257000*4/373.15)/.75
    sec = u*((machines['pump']+machines['batch']-.96*machines['erd'])/.85+heat)
    close(sec, r['SEC'], 1e-10, 'electricity')
    close(minimum/sec, r['eta_II'], 1e-10, 'efficiency')
    close(sum(r['loss'].values()), sec-minimum, 2e-7 if legacy else 1e-7, 'entropy ledger')
    close(r['loss_sum'], sum(r['loss'].values()), 1e-10, 'loss total')
    area = 0.
    peaks = [0., 0., 0., math.inf]
    count = 0
    for md in d['modules']:
        matrix = np.array(md['nodes'])
        require(np.all(np.isfinite(matrix)), 'finite nodes')
        m, w, x, h, low, j, ns = matrix.T[:7]
        require(np.all((m > 0) & (w > 0) & (h > low) & (low >= -.01)), 'state domain')
        require(max(h) <= 75*BAR+.001, 'pressure cap')
        require(np.all(np.diff(m) < 0) and np.all(np.diff(x)>0), 'spatial order')
        batch_mode = md['kind'] == 'batch'
        area += (x[-1]-x[0])/(.95 if batch_mode else 1.)
        if batch_mode:
            close(j, matrix[:, 7]*NU, 2e-17, 'batch volume')
            continue
        sweep = (m*w-md['Ds'])/(w-md['Dw']) if md['kind'] == 'oaro' else None
        _, _, bounds = local(Conditions(), m, sweep, h-low, j, ns)
        count += len(m)
        for i, val in enumerate(bounds):
            peaks[i] = (min if i == 3 else max)(peaks[i], val)
    size = area/volume(prod)/86400
    close(size, r['membrane_area'], 1e-9, 'area')
    return dict(relative_mass_error=residuals.tolist(), SEC=sec, wmin=minimum,
                Sgen_J_K_m3=(sec-minimum)*KWH/T, area=size, within_area_limit=bool(size<=LIMIT),
                product_g_L=salinity(prod), continuous_nodes=count,
                continuous_bounds=peaks if count else None)


def validate(d, frozen, independent, legacy=False):
    """Accept a profile only if it agrees with the independent design solution."""
    summary = global_checks(d, frozen, legacy)
    tol = 5e-6 if legacy else 2e-7
    stats, (segments, traces, machines, raw, product) = independent
    r = d['reported']
    for k in ('SEC', 'wmin', 'eta_II', 'permeate_gL', 'membrane_area', 'water_recovery',
              'mvr_share', 'heat_exchanger_area', 'passes', 'mean_flux_LMH'):
        close(stats[k], r[k], tol, 'reported '+k)
    require(r['loss'].keys() == stats['loss'].keys(), 'loss categories')
    errors = {k: abs(v-r['loss'][k]) for k, v in stats['loss'].items()}
    require(max(errors.values()) < (3e-7 if legacy else 5e-8), 'layer loss')
    close(raw, d['streams']['F'], tol/6, 'feed re-solve')
    close(product, d['streams']['P'], tol/6, 'product re-solve')
    require(len(machines) == len(d['hydraulic']), 'machine count')
    for (kind, flow, lift), (_, typ, v, dp) in zip(machines, d['hydraulic']):
        require(kind == typ and abs(flow/v-1)<tol and abs(lift*BAR-dp)<(1.5 if legacy else .02), 'machine duty')
    require(len(d['modules']) == len(segments)+len(traces), 'profile count')
    deviations = []
    for i, md in enumerate(d['modules']):
        x = np.array(md['nodes'])
        if i < len(segments):
            require(md['kind'] == 'oaro', 'module type')
            seg = segments[i]
            close(seg['offset'], [md['Dw'], md['Ds']], tol/10, 'countercurrent conservation')
            ref = seg['trace']
        else:
            require(md['kind'] == 'batch', 'module type')
            ref = traces[i-len(segments)]
        dif = abs(x[:, 1:1+ref.shape[1]]-ref)
        # Fixed physical scales, including pressure near zero gauge.
        denom = np.array([10., 3000., 75*BAR, 75*BAR, 3e-6, 1e-4, .003])[:ref.shape[1]]
        deviations.append(max(np.max(dif, axis=0)/denom))
    require(max(deviations)<tol/2, 'trajectory')
    return dict(summary=summary, independent=stats, max_ledger_error_kWh_m3=max(errors.values()),
                max_scaled_trajectory_error=max(deviations),
                sections=[{k: v for k, v in row.items() if k not in ('trace', 'offset')}
                          for row in segments])


def recorded_quadrature(d, legacy=False):
    """Integrate the saved profiles directly in area, independently of shooting."""
    p = Conditions(legacy=legacy)
    accum = np.zeros(8)
    errors = []
    batch_errors = []
    node_peak = 0.
    for md in d['modules']:
        x = np.array(md['nodes'])
        f, w, area, h, l, j, js = x.T[:7]
        friction = FRICTION
        if md['kind'] == 'batch':
            fields, checks = axial(p, f, h/BAR, d['design']['j'])
            dw, ns, _, pout, visc, salt, film = fields[:7]
            batch_errors.append([max(abs(dw/x.T[7]-1)), max(abs(ns/js-1)),
                                 max(abs(pout*BAR/l-1))])
            layers = [visc, salt, film, j*0, j*0]
            hyd = l*(NU*x.T[7]+VS*js)+(h-l)*10*d['design']['j']/KWH
            j = x.T[7]*NU
        else:
            sweep = None
            if md['kind'] == 'oaro':
                sweep = (w*f-md['Ds'])/(w-md['Dw'])
                friction *= 2
            layers, _, checks = local(p, f, sweep, h-l, j, js)
            hyd = (h-l)*(j+VS*js)+friction
        node_peak = max(node_peak, checks[2])
        sums = quadrature(area, [j/NU, js, *layers, hyd])
        accum += sums
        errors.append(abs(sums[:2]-[w[-1]-w[0], f[-1]*w[-1]-f[0]*w[0]]))
    residual = np.max(errors, axis=0)
    batch_error = np.max(batch_errors, axis=0) if batch_errors else np.zeros(3)
    u = 1/(KWH*volume(d['streams']['P']))
    loss = d['reported']['loss']
    expected = [loss['viscous_mean_flux']+loss['overpressure_nonuniform_flux'],
                *[loss[key] for key in LAYERS[1:]]]
    hyd = sum(flow*dp*(-1 if typ == 'erd' else 1) for _, typ, flow, dp in d['hydraulic'])
    layer_error = max(abs(accum[2:7]*u-expected))
    energy_error = abs(accum[-1]-hyd)*u
    require(residual[0] < (1e-6 if legacy else 3e-8) and
            residual[1] < (5e-8 if legacy else 2e-9), 'recorded flow quadrature')
    require(max(batch_error) < (1e-6 if legacy else 3e-8), 'recorded batch replay')
    require(max(layer_error, energy_error) < (5e-7 if legacy else 1e-8), 'recorded energy')
    return dict(max_abs_kg_s=residual[0], max_abs_mol_s=residual[1],
                max_batch_relative_water_salt_pressure=batch_error.tolist(),
                max_layer_kWh_m3=layer_error, net_hydraulic_error_kWh_m3=energy_error,
                peak_m=node_peak, peak_halite_SI=phase(node_peak)[0])


def control_suite(d, frozen, solution):
    # Every attack must trip its designated rule on an initially clean case.
    validate(d, frozen, solution)
    def shift(c, a, b):
        losses = c['reported']['loss']
        losses[a] -= .01
        losses[b] += .01
    def corrupt(name, c):
        r, st = c['reported'], c['streams']
        node = c['modules'][0]['nodes'][3]
        tank = c['modules'][-1]['nodes'][3]
        if name == 'second law':
            r['SEC'] = r['wmin']*.999
        elif name == 'negative entropy':
            r['loss']['ecp_feed'] = -.01
        elif name == 'salt balance':
            st['F'][1] *= 1+1e-8
        elif name == 'water balance':
            st['P'][0] *= 1+1e-8
        elif name == 'ICP orientation':
            node[6] = 4800*node[5]
        elif name == 'halite':
            st['B'][1] = 6.4*st['B'][0]
        elif name == 'pressure cap':
            node[3] = 75.01*BAR
        elif name == 'water transport':
            node[5] *= 1.001
        elif name == 'salt transport':
            # Perturb Js and restore the water law by adjusting pressure.
            node[6] *= 1.01
            f, w, _, _, low, j, salt = node
            md = c['modules'][0]
            s = (w*f-md['Ds'])/(w-md['Dw'])
            q = salt/j
            wall = mol(q+(concentration(f)-q)*math.exp(j/.000022))
            inner = mol(q+(concentration(s)-q)*math.exp(-j*(1/.000022+400e-6/1.5e-9)))
            node[3] = low+j*KWH*BAR/1.5+osm(wall)-osm(inner)
        elif name == 'area':
            r['membrane_area'] *= .99
        elif name == 'Gibbs work':
            r['wmin'] *= .9
        elif name == 'electricity':
            c['hydraulic'][0][2] *= 1.1
        elif name == 'layer loss':
            shift(c, 'icp_support', 'ecp_sweep')
        elif name == 'trajectory':
            tank[6] *= 1.01
        elif name == 'finite nodes':
            node[5] = float('nan')
        elif name == 'batch volume':
            tank[5] *= 1.001
        elif name == 'machine or membrane constants':
            c['phys']['S_um'] = 200.
        elif name == 'design data':
            c['design']['sections'][0]['bleed'] = .5
        elif name == 'product blending':
            st['dist'] *= .9
        elif name == 'reported permeate_gL':
            r['permeate_gL'] *= .8
        else:
            raise ValueError(name)

    tests = ['second law', 'negative entropy', 'salt balance', 'water balance', 'ICP orientation',
             'halite', 'pressure cap', 'water transport', 'salt transport', 'area', 'Gibbs work',
             'electricity', 'layer loss', 'trajectory', 'finite nodes', 'batch volume',
             'machine or membrane constants', 'design data', 'product blending', 'reported permeate_gL']
    rejected = []
    for name in tests:
        c = deepcopy(d)
        corrupt(name, c)
        try:
            validate(c, frozen, solution)
        except Violation as v:
            require(str(v) == name, f'{name} tripped unrelated check {v}')
            rejected.append(name)
        else:
            raise Violation('accepted '+name)
    ceiling = phase(TARGET)[1]
    scale(TARGET, ceiling*.999)
    try:
        scale(TARGET, ceiling*1.001)
    except Violation as v:
        require(str(v) == 'gypsum', 'wrong scale rejection')
        rejected.append(str(v))
    require(len(rejected) == len(tests)+1, 'negative controls')
    return dict(rejected=rejected, total=len(tests)+1)


def stress_job(job):
    design, changes = job
    r, _ = resolve(design, Conditions(**changes))
    return {k: r[k] for k in ('SEC', 'wmin', 'eta_II', 'membrane_area', 'within_area_limit',
                              'permeate_gL', 'water_recovery', 'Sgen_J_K_m3', 'closure_kWh_m3',
                              'peak_membrane_m')}


def matched_duty(profiles, winner):
    """Conservative comparator for the NaCl model. Give lower-salinity cases
    a free feed bypass to reach the winning salinity. All volumes are additive.
    """
    target = salinity(profiles[winner]['streams']['P'])
    reference = profiles[winner]['reported']
    rows = {}
    for key, data in profiles.items():
        stats = data['reported']
        if stats['membrane_area'] > LIMIT:
            continue
        streams = data['streams']
        raw, brine, prod = [np.array(streams[k]) for k in 'FBP']
        bypass = (target-salinity(prod))/(salinity(raw)-target)
        require(bypass >= 0., 'matched salinity eligibility')
        added = raw*(bypass*volume(prod)/volume(raw))
        mixed = prod+added
        feed = raw+added
        close(salinity(mixed), target, 1e-11, 'bypass concentration')
        close(feed, mixed+brine, 1e-11, 'bypass mass')
        u = 1/(volume(mixed)*KWH)
        mixing = (free(prod)+free(added)-free(mixed))*u if bypass else 0.
        minimum = (free(brine)+free(mixed)-free(feed))*u
        close(minimum, reference['wmin'], 1e-10, 'matched Gibbs duty')
        sec = stats['SEC']/(1+bypass)
        close(sec-minimum, stats['loss_sum']/(1+bypass)+mixing, 1e-8, 'bypass entropy')
        require(mixing >= 0, 'bypass mixing')
        rows[key] = dict(SEC=sec, area=stats['membrane_area']/(1+bypass),
                         bypass_volume_fraction=bypass/(1+bypass), mixing_kWh_m3=mixing,
                         wmin=minimum, water_recovery=mixed[0]/feed[0])
    return dict(product_g_L=target, results=rows)


def refutations():
    # A uniform high-flux root is feasible but need not minimize work.
    x = .75
    gain = x-x*x
    floor = 2*gain/(1+math.sqrt(1-4*gain))
    require(x > floor, 'high branch')
    # Equal bulk concentrations, no films, ideal pi(c)=c, zero salt volume.
    # K=A=1 and J K=.01. The support attenuates the sweep before the active face.
    j, leak = .01, 1e-5
    decline = -math.expm1(-j)
    q = leak*decline/(j+leak*decline)
    inner = 1-(1-q)*decline
    pressure = j+1-inner
    close(j*q, leak*(1-inner), 1e-16, 'example salt law')
    linear = 2*j + leak/j*(pressure-j)**2
    require(pressure < linear, 'finite-support counterexample')
    return dict(uniform=dict(work=x, gain=gain, floor=floor),
                finite_support=dict(J=j, B=leak, q=q, ci=inner, actual_loss_per_water=pressure,
                                    proposed_linear_lower_bound=linear))


def main():
    folder = Path(sys.argv[1]) if len(sys.argv)>1 else HERE
    target = Path(sys.argv[2]) if len(sys.argv)>2 else folder/'r2_audit_results.json'
    cases = read(HERE/'architectures.json')
    designs = {d['label']: d for d in cases['main']}
    prof = read(folder/'profiles.json')
    bench = read(folder/'benchmark_results.json')
    theory = read(folder/'theory_results.json')
    require(prof.keys() == designs.keys() and len(prof) == 6, 'design coverage')
    require(theory['passed'] == theory['total'] and bench['all_checks'], 'upstream checks')
    require(cases['conventions']['area_cap_m2_per_m3_per_day'] == LIMIT, 'area convention')
    report = dict(refutations=refutations(), thermo=thermodynamics(read(folder/'nacl.json'), theory), profiles={})
    original = read(HERE/'original_case.json')
    old = original['profile']
    base = old['reported']['name']
    ranked = sorted((k for k in prof if prof[k]['reported']['membrane_area'] <= LIMIT),
                    key=lambda k: prof[k]['reported']['SEC'])
    winner = ranked[0]
    require(prof[winner]['arch'] == 'hybrid' and prof[base]['reported']['membrane_area'] > LIMIT,
            'area classification')
    report['lowest_SEC_within_cap'] = winner
    scenarios = {'nominal': {}, 'S x2': dict(support=800), 'S x3': dict(support=1200),
              'B x2': dict(salt=.2), 'pump 75%': dict(pump=.75),
              '15 C': dict(temp=288.15), '35 C': dict(temp=308.15),
              'fouled': dict(water=1.05, salt=.15, film=1.54e-5)}
    baseline = designs['Batch RO + MVR']['design']
    ref = {**baseline, 'm_top': baseline['m_ro'], 'sections': []}
    report['stress'] = {}
    with ProcessPoolExecutor(max_workers=6) as pool:
        hybrids = {k: pool.submit(resolve, designs[k]['design'], Conditions(), d['modules'])
                   for k, d in prof.items() if d['arch']=='hybrid'}
        legacy = pool.submit(resolve, designs[base]['design'], Conditions(legacy=True), old['modules'])
        tests = {}
        for k, change in scenarios.items():
            tests[k] = [pool.submit(stress_job, (design, change)) for design in
                        (designs[winner]['design'], designs[base]['design'], ref)]
        for key, d in prof.items():
            require(d['reported']['SEC'] == next(r['SEC'] for r in bench['main'] if r['label']==key),
                    'benchmark consistency')
            if key in hybrids:
                data = validate(d, designs[key], hybrids[key].result())
            else:
                data = dict(summary=global_checks(d, designs[key]))
            data['direct'] = recorded_quadrature(d)
            report['profiles'][key] = data
            print(f"{key}  direct layer error {data['direct']['max_layer_kWh_m3']:.2e} kWh/m3", flush=True)
        data = validate(old, designs[base], legacy.result(), True)
        data['direct'] = recorded_quadrature(old, True)
        print(f"Archived case  max trajectory error {data['max_scaled_trajectory_error']:.2e}", flush=True)
        report['original'] = data
        report['negative_controls'] = control_suite(prof[winner], designs[winner], hybrids[winner].result())
        for k, jobs in tests.items():
            hybrid, prior, batch_only = [job.result() for job in jobs]
            report['stress'][k] = dict(changes=scenarios[k], hybrid=hybrid, original_settings=prior,
                                        batch_MVR=batch_only,
                                        SEC_saving_vs_batch_MVR=batch_only['SEC']-hybrid['SEC'])
    require(not report['original']['summary']['within_area_limit'], 'archived cap breach')
    for model, case in [('hybrid', winner), ('original_settings', base), ('batch_MVR', 'Batch RO + MVR')]:
        ref_values = report['stress']['nominal'][model]
        for key in ('SEC', 'permeate_gL', 'membrane_area', 'wmin'):
            close(ref_values[key], prof[case]['reported'][key], 2e-7, 'stress baseline '+key)
    report['matched_duty'] = matched_duty(prof, winner)
    report['checks_passed'] = True
    target.write_text(json.dumps(report, indent=2, allow_nan=False, default=float)+'\n')
    print(f"{len(prof)} current profiles, archived profile, {len(scenarios)} scenarios, "
          f"{len(report['negative_controls']['rejected'])} controls rejected")


if __name__ == '__main__':
    main()
