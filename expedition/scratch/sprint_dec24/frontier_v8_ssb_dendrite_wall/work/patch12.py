p='deliverable/coupled_ccd_solver.py'; s=open(p).read()
def rep(a,b,k=1):
    global s
    if s.count(a)!=k: raise SystemExit(f'{s.count(a)} x {a[:70]}')
    s=s.replace(a,b)
rep('''import json
import math
import sys
from functools import lru_cache
''','''import argparse
import json
import math
import multiprocessing
import os
import time
from functools import lru_cache
from pathlib import Path

for _k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_k, '1')
''')
a=s.index("if __name__ == '__main__':")
s=s[:a]+r'''# ----------------------------------------------------------------- closed-form bounds
def creep_moment():
    """c_n = int_0^1 h(s) n/(n+1) [1 - (1-s)^((n+1)/n)] ds for the edge crack."""
    y, w = graded([], 34)
    return float(np.sum(w*hbar(y)*NCR/(NCR + 1)*(1 - y**(2*(NCR + 1)/NCR))))


def creep_floor(c):
    """Lower bound on the CCD from extrusion alone (no skin): deposition is at most J(a), width at least w0."""
    B, a = 3**((NCR + 1)/2)*c['A'], c['a']
    room = c['KIc'] - moments()[0]*math.sqrt(a)*c['sigma']
    if c['skin'] is not None or room <= 0:
        return 0.0
    g = room/(creep_moment()*a**1.5)
    Jtip = B*c['w0']**(NCR + 2)*g**NCR/((NCR + 2)*(VLI/F)*a)
    lo, hi = 0.0, Jtip                             # J(a) = BV(eta(j) + j a/kappa) >= j
    for _ in range(200):
        j = 0.5*(lo + hi)
        J = 2*c['i0']*math.sinh(min((eta_bv(j, c) + j*a/c['kappa'])*F/(2*RG*c['T']), 600))
        lo, hi = (j, hi) if J < Jtip else (lo, j)
    return lo


def kinetic_ceiling(c):
    """Upper bound on the CCD of a skin-free flaw whose wall sits at one potential (kappa -> infinity).
    Chebyshev bounds the mean pressure, Jensen bounds the influx, and the widest channel bounds the outflow."""
    a, n = c['a'], NCR
    PR = c['KIc']/(moments()[0]*math.sqrt(a))
    if PR <= c['sigma']:
        return 0.0
    umax = 2.92                                    # u/(p a/E') at the mouth under uniform pressure is 2.908

    def fractures(j):
        cap = c['sigma'] + F/VLI*eta_bv(j, c)
        if cap <= PR:
            return False
        wmax = c['w0'] + umax*cap*a/c['Ep'] + 2e-9
        JR = 2*c['i0']*math.sinh((cap - PR)*VLI/(2*RG*c['T']))
        m = min(JR/j, 1.0)
        # outflow law q = c1 g^n + c2 g at the widest channel, inverted pointwise
        c1 = 3**((n + 1)/2)*c['A']*wmax**(n + 2)/(n + 2)
        c2 = wmax*c['D']*VLI/(RG*c['T'])
        y, w = gl01(40)
        s = m*(1 - y**2)
        q = VLI/F*j*a*(m - s)
        lo, hi = np.zeros_like(q), np.minimum((q/c1)**(1/n), q/c2)
        for _ in range(80):
            g = 0.5*(lo + hi)
            up = c1*g**n + c2*g < q
            lo, hi = np.where(up, g, lo), np.where(up, hi, g)
        return c['sigma'] + a*float(np.sum(w*2*y*m*(1 - s)*lo)) > PR
    lo, hi = 0.0, 1.0
    while not fractures(hi):
        hi *= 2
        if hi > 1e9:
            return math.inf
    for _ in range(80):
        mid = 0.5*(lo + hi)
        lo, hi = (lo, mid) if fractures(mid) else (mid, hi)
    return hi


# ----------------------------------------------------------------- designs
FLAWS = (0.5, 1.0, 2.0, 5.0, 10.0, 20.0)      # um
TEMPS = (20, 40, 60)                          # C
DEPTH = 20e-6                                 # skin depth, equal to the deepest flaw covered
SPMAX = 20.0                                  # MPa, largest stack pressure searched
HPLATE = 500e-6
TREF = 20                                     # C, temperature at which skins are sized
CAP = 1.0e-4                                  # ohm m2, low-resistance contact layer at 298 K


def pressure_for_strip(T_C, j, **kw):
    lo, hi = 0.0, 200e6
    for _ in range(100):
        mid = 0.5*(lo + hi)
        lo, hi = (mid, hi) if strip_limit(T_C, mid, **kw) < j else (lo, mid)
    return hi


@lru_cache(None)
def sized_skin(se, jt, asr):
    """Skin sized at TREF for target jt (A/m2), at the stack pressure that keeps stripping void free there."""
    sg = pressure_for_strip(TREF, jt)
    kw = {} if asr is None else dict(asr=asr*math.exp(33.8e3/RG*(1/(TREF + 273.15) - 1/298.15)))
    return load_line_skin(make_case(se, TREF, DEPTH, 0.01*DEPTH, sg, **kw), jt*(1 + 2e-3), DEPTH)


def design(name, se, T_C, a, sigma):
    """Case dictionary for one named design and one flaw.  Flaw half-width is depth/100 before treatment."""
    w0, kw = 0.01*a, {}
    cap = CAP*math.exp(33.8e3/RG*(1/(T_C + 273.15) - 1/298.15))
    if name == 'soft_interlayer':              # conformal 5 ohm cm2 layer on the surface and inside flaws
        kw = dict(R_surf=5e-4*cap/CAP, R_wall=5e-4*cap/CAP)
    elif name == 'cap':
        kw = dict(asr=cap)
    elif name == 'step_skin':                  # same impulse and depth as load_line_skin
        kw = dict(skin=step_skin(sized_skin(se, 50.0, None)['impulse']/DEPTH, DEPTH))
    elif name == 'load_line_skin':
        kw = dict(skin=sized_skin(se, 50.0, None)['skin'])
    elif name == 'cap_load_line_5':
        kw = dict(asr=cap, skin=sized_skin(se, 50.0, CAP)['skin'])
    elif name == 'cap_load_line_10':
        kw = dict(asr=cap, skin=sized_skin(se, 100.0, CAP)['skin'])
    elif name == 'widened_flaw':               # isotropic etch opens each wall by 300 nm
        w0 += 300e-9
    elif name == 'lined_flaw':                 # 50 ohm cm2 film on flaw walls only, w0/(n+3) thick
        kw = dict(R_wall=50e-4*cap/CAP)
        w0 *= 1 - 1/(NCR + 3)
    else:
        need(name == 'bare', 'unknown design '+name)
    return make_case(se, T_C, a, w0, sigma, **kw)


DESIGNS = ('bare', 'soft_interlayer', 'cap', 'widened_flaw', 'lined_flaw', 'step_skin', 'load_line_skin',
           'cap_load_line_5', 'cap_load_line_10')
SKINNED = {'step_skin': (50.0, None), 'load_line_skin': (50.0, None), 'cap_load_line_5': (50.0, CAP),
           'cap_load_line_10': (100.0, CAP)}


def strip_kw(name):
    return dict(r_void=0.3e-6) if name == 'soft_interlayer' else {}     # soft layer assumed to fill contact gaps


def depths():
    return np.r_[np.array(FLAWS), 12.0, 14.0, 16.0, 18.0]*1e-6


def worst(name, se, T, sigma):
    fl = [(floor_ccd(design(name, se, T, a, sigma)), a) for a in depths()]
    return min(fl)


def joint(name, se, T):
    """Stack pressure at which the guaranteed plating limit meets the void-free stripping limit."""
    lo, hi = 0.0, SPMAX*1e6
    if worst(name, se, T, hi)[0] >= strip_limit(T, hi, **strip_kw(name)):
        lo = hi
    else:
        for _ in range(34):
            mid = 0.5*(lo + hi)
            ok = worst(name, se, T, mid)[0] >= strip_limit(T, mid, **strip_kw(name))
            lo, hi = (mid, hi) if ok else (lo, mid)
    j, a = worst(name, se, T, lo)
    js = strip_limit(T, lo, **strip_kw(name))
    return dict(sigma=lo/1e6, plate_floor=j/10, strip=js/10, joint=min(j, js)/10, worst_flaw=a*1e6)


def fin(v):
    return None if math.isinf(v) else v


def solved(c):
    """Coupled CCD with its own checks: charge, far field, and the pressure ceiling of the theorem."""
    j, r = ccd(c)
    if r is None:
        return dict(ccd=0.0)
    line = c['sigma'] + F/VLI*(eta_bv(r['j'], c) + c['R_surf']*r['j'] + r['j']*r['x']/c['kappa'])
    return dict(ccd=fin(j/10), charge=abs(r['charge']), farfield=abs(r['farfield']), residual=float(r['residual']),
                ceiling=float((r['p']/line).max()))


def task_joint(a):
    name, se, T = a
    out = joint(name, se, T)
    five = worst(name, se, T, 5e6)[0]/10
    out['at_5MPa'] = dict(plate_floor=five, strip=strip_limit(T, 5e6, **strip_kw(name))/10)
    out['at_5MPa']['joint'] = min(out['at_5MPa'].values())
    c = design(name, se, T, 20e-6, out['sigma']*1e6)
    for h in (10.0, 1.0):
        c['harden'], c['A'] = h, creep_A(c['T'], h)
        out[f'coupled_x{h:.0f}'] = solved(c)
    return dict(kind='joint', design=name, se=se, T=T, **out)


def task_flaw(a):
    name, se, um, h = a
    c = design(name, se, 25, um*1e-6, 5e6)
    c['harden'], c['A'] = h, creep_A(c['T'], h)
    return dict(kind='flaw', design=name, se=se, a=um, harden=h, floor=floor_ccd(c)/10, **solved(c))


def task_grid(a):
    se, h, um, skin, grid = a
    c = make_case(se, 25, um*1e-6, um*1e-8, 5e6, harden=h,
                  skin=sized_skin(se, 50.0, None)['skin'] if skin else None)
    j, r = ccd(c, tuple(grid))
    return dict(kind='grid', se=se, harden=h, a=um, skin=skin, grid=list(grid), ccd=j/10, charge=abs(r['charge']),
                farfield=abs(r['farfield']))


def task_pulse(a):
    h, period, duty, off = a
    c = make_case('LLZO', 25, 10e-6, 1e-7, 5e6, harden=h)
    j = 0.8*ccd(c, (6, 2, 12))[0]
    return dict(kind='pulse', harden=h, **pulse(c, j, period, duty, off*j))


def task_bounds(seed):
    """Random skin-free flaws: floor <= coupled CCD always, and <= ceiling when the wall potential is uniform."""
    rng = np.random.default_rng(seed)
    rows = []
    for k in range(3):
        se = ('LLZO', 'LPSCl')[int(rng.integers(2))]
        a = 10**rng.uniform(0.3, 1.4)*1e-6
        c = make_case(se, float(rng.uniform(20, 60)), a, a*10**rng.uniform(-2.6, -1.7), float(rng.uniform(1, 10))*1e6,
                      harden=10**float(rng.uniform(0, 1.3)))
        if k == 2:
            c['kappa'] = 1e4
        j, _ = ccd(c, jmax=1e5)
        rows.append(dict(se=se, uniform=k == 2, a=a*1e6, w0=c['w0']*1e9, harden=c['harden'], floor=floor_ccd(c)/10,
                         creep=creep_floor(c)/10, ccd=fin(j/10), upper=fin(kinetic_ceiling(c)/10) if k == 2 else None))
    return dict(kind='bounds', seed=seed, rows=rows)


def task_profile(a):
    tag, se, um, h, name = a
    c = design(name, se, 25, um*1e-6, 5e6)
    c['harden'], c['A'] = h, creep_A(c['T'], h)
    j, r = ccd(c)
    sk = c['skin']
    keep = {k: c[k] for k in ('a', 'w0', 'sigma', 'Ep', 'KIc', 'kappa', 'T', 'A', 'D', 'i0', 'R_surf', 'R_wall')}
    return dict(kind='profile', tag=tag, se=se, design=name, harden=h, case=keep, j=j, K=r['K'], Kskin=r['Kskin'],
                qmouth=r['qmouth'], skin=None if sk is None else [sk.x.tolist(), sk.s.tolist()],
                **{k: r[k].tolist() for k in ('x', 'p', 'w', 'jn', 'phiw', 'sf', 'je', 'phif')})


RUN = {f.__name__: f for f in (task_joint, task_flaw, task_grid, task_pulse, task_bounds, task_profile)}


def go(t):
    return RUN[t[0]](t[1])


def sensitivity():
    """How the guaranteed plating limit of the deepest flaw moves when one input is wrong.  LLZO, 25 C, 15 MPa."""
    rows = []
    for name in ('bare', 'step_skin', 'load_line_skin', 'cap_load_line_5'):
        def fl(a=20e-6, **kw):
            c = design(name, 'LLZO', 25, a, 15e6)
            c.update(kw)
            if 'asr' in kw:
                c['i0'] = RG*c['T']/(F*kw['asr'])
            return floor_ccd(c)/10
        base = design(name, 'LLZO', 25, 20e-6, 15e6)
        rows.append(dict(design=name, nominal=fl(), toughness_quarter=fl(KIc=0.25e6), kappa_half=fl(kappa=base['kappa']/2),
                         interface_x5=fl(asr=5*base['asr']), flaw_22um=fl(22e-6), flaw_30um=fl(30e-6)))
    return rows


def skins():
    out = []
    for se in ELECTROLYTES:
        for name, (jt, asr) in SKINNED.items():
            if name == 'step_skin':
                continue
            k = sized_skin(se, jt, asr)
            sg = pressure_for_strip(TREF, jt)
            kw = {} if asr is None else dict(asr=asr*math.exp(33.8e3/RG*(1/(TREF + 273.15) - 1/298.15)))
            c = make_case(se, TREF, DEPTH, 0.01*DEPTH, sg, **kw)
            aa = np.linspace(k['onset'] + 1e-9, DEPTH, 200)
            m0 = moments()[0]
            step = float(np.max(demand(c, jt*(1 + 2e-3), aa, c['KIc'])/(m0*np.sqrt(aa))))
            out.append(dict(se=se, design=name, target=jt/10, sigma=sg/1e6, onset=k['onset']*1e6, depth=DEPTH*1e6,
                            peak=k['s'].max()/1e6, impulse=k['impulse'], dual_gap=k['dual_gap'],
                            uniform_level=step/1e6, uniform_impulse=step*DEPTH,
                            tension_500um=balance(k['impulse'], DEPTH, 500e-6)/1e6,
                            tension_100um=balance(k['impulse'], DEPTH, 100e-6)/1e6,
                            x=k['x'].tolist(), s=k['s'].tolist()))
    return out


def main():
    cli = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    cli.add_argument('--out', type=Path, default=Path('.'))
    cli.add_argument('--workers', type=int, default=4)
    args = cli.parse_args()
    t0 = time.monotonic()
    ops()
    for se in ELECTROLYTES:                        # build shared operators once, before the workers fork
        for jt, asr in set(SKINNED.values()):
            sized_skin(se, jt, asr)
    g1, g2 = GRID, (2*GRID[0], GRID[1], 2*GRID[2])
    tasks = [('task_grid', (se, h, a, sk, g)) for g in (g2, g1)
             for se, h, a, sk in (('LLZO', 1.0, 20.0, False), ('LLZO', 10.0, 20.0, False), ('LPSCl', 1.0, 20.0, False),
                                  ('LPSCl', 10.0, 2.0, False), ('LLZO', 10.0, 20.0, True))]
    tasks += [('task_pulse', q) for q in ((1.0, 0.1, 0.5, 0.0), (1.0, 3.0, 0.5, 0.0), (1.0, 100.0, 0.2, 0.0),
                                          (10.0, 3.0, 0.5, 0.0), (10.0, 100.0, 0.5, -0.25))]
    tasks += [('task_joint', (d, se, T)) for d in DESIGNS for se in ELECTROLYTES for T in TEMPS]
    tasks += [('task_flaw', (d, se, a, 10.0)) for d in DESIGNS for se in ELECTROLYTES for a in FLAWS]
    tasks += [('task_bounds', k) for k in range(8)]
    tasks += [('task_profile', q) for q in (('llzo_bulk', 'LLZO', 20.0, 1.0, 'bare'), ('llzo_strong', 'LLZO', 20.0, 10.0, 'bare'),
                                            ('lpscl_bulk', 'LPSCl', 5.0, 1.0, 'bare'),
                                            ('llzo_skin', 'LLZO', 20.0, 10.0, 'load_line_skin'))]
    with multiprocessing.get_context('fork').Pool(min(args.workers, 4)) as pool:
        rows = pool.map(go, tasks, chunksize=1)
    res = {k: [{a: b for a, b in r.items() if a != 'kind'} for r in rows if r['kind'] == k]
           for k in ('grid', 'joint', 'flaw', 'pulse', 'bounds')}
    m0, m1 = moments()
    res['constants'] = dict(m0=m0, m1=m1, creep=creep_moment(), Y0=m0/math.sqrt(math.pi), Y1=m1/math.sqrt(math.pi))
    res['skins'], res['sensitivity'] = skins(), sensitivity()
    res['stripping'] = []
    for T, sp in ((25, 3), (25, 7), (20, 5), (60, 5)):
        j = strip_limit(T, sp*1e6)
        res['stripping'].append(dict(T=T, sigma=sp, limit=j/10,
                                     bvp=[strip_bvp(T, sp*1e6, j, n)['S0']/strip_params(T, sp*1e6)['Sc'] - 1 for n in (24, 48)]))
    check(res)
    (args.out/'results.json').write_text(json.dumps(res, indent=1, allow_nan=False)+'\n')
    (args.out/'profiles.json').write_text(json.dumps([{a: b for a, b in r.items() if a != 'kind'}
                                                      for r in rows if r['kind'] == 'profile'], allow_nan=False)+'\n')
    print(f"solver: {len(tasks)} tasks, {time.monotonic() - t0:.1f} s")


def check(res):
    """Fail closed on anything the write-up relies on."""
    g = res['grid']
    n = len(g)//2
    for f, c in zip(g[:n], g[n:]):
        need(abs(c['ccd']/f['ccd'] - 1) < 1e-4, f"grid refinement {c}")
    need(abs(res['constants']['Y0'] - Y_UNIFORM) < 1e-8, 'edge-crack constant')
    for r in res['flaw'] + [dict(x['coupled_x10'], floor=0) for x in res['joint']]:
        if 'charge' in r:
            need(r['charge'] < 1e-12 and r['residual'] < 1e-9 and r['farfield'] < 2e-3, f'conservation {r}')
            need(r['ceiling'] < 1 + 1e-6, f'pressure above the ceiling {r}')
        need(r['ccd'] is None or r['ccd'] >= r['floor']*(1 - 1e-6), f'floor violated {r}')
    for b in res['bounds']:
        for r in b['rows']:
            j = math.inf if r['ccd'] is None else r['ccd']
            need(j >= max(r['floor'], r['creep'])*(1 - 1e-6), f'lower bound violated {r}')
            need(r['upper'] is None or j <= r['upper']*(1 + 1e-6), f'upper bound violated {r}')
    for r in res['pulse']:
        need(r['K_peak'] > r['K_dc'], f'pulse beats direct current {r}')
    for r in res['stripping']:
        need(max(abs(v) for v in r['bvp']) < 1e-9, 'stripping profile')


if __name__ == '__main__':
    main()
'''
open(p,'w').write(s)
