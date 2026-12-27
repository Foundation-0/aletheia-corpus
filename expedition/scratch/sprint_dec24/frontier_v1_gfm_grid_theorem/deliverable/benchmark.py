"""Head-to-head stress suite.  One kernel, one plant, one judge; the controller is the only thing that changes."""
import math
import random

import sys
import json
import os
from pathlib import Path
from multiprocessing import Pool
sys.path.insert(0,str(Path(__file__).resolve().parent))
import grid
import numpy as np

NAMES = ('tri3', 'case9', 'case14', 'case39')
CTRL = ('droop', 'dvoc', 'dvoc_stiff', 'spro', 'spro_nofilter', 'spro_noretract')
MAIN = ('droop','dvoc','spro','spro_nofilter')
TCS = (.05, .1, .15, .2, .3, .4, .5, .75, 1., 1.5, 2., 3., 5.)
LOADS = [round(.80 + .02 * k, 2) for k in range(14)]


def stages(sc, tc, post):
    return [(.1, (), None, None), (.1 + tc, (), sc['fault'], None), (.1 + tc + post, sc['trip'], None, None)]


def run(job):
    key, sc, tune, plant, post, kw = job
    g = grid.Grid(sc['name'], sc['load'], sc['rx'], sc['imax'])
    t = dict(grid.TUNED[tune], **kw.get('tune', {}))
    tc = kw.get('tc', sc['tc'])
    dw = [kw['clock'] * (-1) ** k for k in range(g.n)] if 'clock' in kw else None
    rows, peak = grid.simulate(g, sc['i'], sc['v'], stages(sc, tc, post), t, plant, h=kw.get('h', 2e-5) if plant == 'emt' else None,
                               cpl=kw.get('cpl', 0.), dw=dw)
    r = grid.judge(rows, g.n, sc['v'], .1 + tc, peak)
    return key,r['ok'],r['slip'],round(r['ts'],4) if r['ok'] else None,r['peak'],r['diverged'],r['resync']


def jobs(extended=False):
    J = []
    compare = CTRL if extended else MAIN
    for a, nm in enumerate(NAMES):
        S = grid.scenarios(9000 + a, 40, [nm])
        J += [(('dae', c, nm), sc, c, 'dae', 5., {}) for c in compare for sc in S]
        J += [(('emt', c, nm), sc, c, 'emt', 2.5, {}) for c in compare for sc in S[:16]]
        J += [(('step', c, nm, k), sc, c, 'emt', 2.5, dict(h=1e-5)) for c in ('droop', 'dvoc', 'spro') for k, sc in enumerate(S[:4 if extended else 2])]
        J += [(('step2', c, nm, k), sc, c, 'emt', 2.5, {}) for c in ('droop', 'dvoc', 'spro') for k, sc in enumerate(S[:4 if extended else 2])]
    if not extended:
        random.Random(1).shuffle(J)
        return J
    H = [sc for nm in NAMES[1:] for sc in grid.scenarios(7700, 5, [nm], het=1.)]      # bolted, unequal dispatch: CCT
    for k, sc in enumerate(H):
        sc = dict(sc, fault=(sc['fault'][0], math.inf))
        J += [(('cct', c, k, tc), sc, c, 'dae', 5., dict(tc=tc)) for c in CTRL for tc in TCS]
    for nm, trip, bus in (('case9', (5,), 6), ('case14', (3,), 3), ('case39', (23,), 15)):               # loading sweep
        for s in LOADS:
            g = grid.Grid(nm, s)
            i, v, res = grid.dispatch_prop(g.z()[0], g.Imax)
            if res > 1e-8 or max(abs(a) / b for a, b in zip(i, g.Imax)) >= 1:
                J.append((('load', None, nm, s), None, None, None, None, None))
                continue
            sc = dict(name=nm, load=s, rx=None, imax=None, trip=trip, fault=(bus, math.inf), tc=.2, i=i, v=v)
            J += [(('load', c, nm, s), sc, c, 'dae', 5., {}) for c in CTRL[:4]]
    # attempts to break the new law
    for nm in NAMES[:3]:
        S = grid.scenarios(5100, 6, [nm])
        for tc in (2., 5., 10.):
            J += [(('break', 'fault %gs' % tc, 'dae'), sc, 'spro', 'dae', 5., dict(tc=tc)) for sc in S]
        for cp in (.25, .5, .75, 1.):
            J += [(('break', 'constant-power load share %g' % cp, 'emt'), sc, 'spro', 'emt', 2.5, dict(cpl=cp)) for sc in S]
        for wf in (30., 3000.):
            J += [(('break', 'voltage filter %g rad/s' % wf, 'emt'), sc, 'spro', 'emt', 2.5, dict(tune=dict(wf=wf))) for sc in S]
        J += [(('break', 'no voltage filter', 'emt'), sc, 'spro', 'emt', 2.5, dict(tune=dict(wf=0.))) for sc in S]
        for ck in (.01, .1):
            J += [(('break', 'clock error +-%g Hz' % ck, 'dae'), sc, 'spro', 'dae', 5., dict(clock=ck * 2 * math.pi)) for sc in S]
        for sp in (10., 30.):
            J += [(('break', 'R/X spread x%g' % sp, 'emt'), sc, 'spro', 'emt', 2.5, {}) for sc in grid.scenarios(5200, 6, [nm], rxspan=sp)]
    random.Random(1).shuffle(J)
    return J


def summarise(R):
    out = dict(survival={}, cct={}, loading={}, failure_boundary={})
    for pl in ('dae', 'emt'):
        for c in CTRL:
            q = [r for r in R if r[0][0] == pl and r[0][1] == c]
            if not q:
                continue
            ts = sorted(r[3] for r in q if r[1])
            out['survival'][pl + ' ' + c] = dict(
                passed=sum(r[1] for r in q), total=len(q), slips=sum(r[2] for r in q), resync=sum(r[6] for r in q), divergent=sum(r[5] for r in q),
                median_s=float(np.median(ts)) if ts else None,
                peak_current=round(max((r[4] for r in q if r[4] is not None), default=0.), 9), by_network={nm: sum(r[1] for r in q if r[0][2] == nm) for nm in NAMES})
    d = {r[0]: r[1] for r in R if r[0][0] in ('step', 'step2')}
    k = [x[1:] for x in d if x[0] == 'step']
    out['emt_step_halving_same_verdict'] = '%d/%d' % (sum(d[('step',) + x] == d[('step2',) + x] for x in k), len(k))
    for c in CTRL:
        if not any(r[0][:2]==('cct',c) for r in R):
            continue
        L = []
        for k in range(15):
            d = {r[0][3]: r[1] for r in R if r[0][0] == 'cct' and r[0][1] == c and r[0][2] == k}
            best = 0.
            for tc in TCS:
                if not d[tc]:
                    break
                best = tc
            L.append(best)
        L.sort()
        out['cct'][c] = dict(worst=L[0], median=L[7], at_grid_limit=sum(x == TCS[-1] for x in L), cases=15, all=L)
    for nm in NAMES[1:]:
        if not any(r[0][0]=='load' and r[0][2]==nm for r in R):
            continue
        out['loading'][nm] = dict(dispatch_succeeded_up_to=max(s for s in LOADS if any(r[0][0] == 'load' and r[0][1] and r[0][2:] == (nm, s) for r in R)))
        for c in CTRL[:4]:
            if not any(r[0][:2]==("load",c) for r in R):
                continue
            good = 0
            for s in LOADS:
                if not any(r[0] == ('load', c, nm, s) and r[1] for r in R):
                    break
                good = s
            out['loading'][nm][c] = good
    for k in sorted({r[0][1:] for r in R if r[0][0] == 'break'}):
        q = [r for r in R if r[0][1:] == k and r[0][0] == 'break']
        out['failure_boundary'][' / '.join(k)] = '%d/%d' % (sum(r[1] for r in q), len(q))
    return out


def trajectory_jobs(certs):
    """Certified fault-ride-through: bolted fault of the certified duration at EVERY bus, then the certified trip."""
    return [(k, b) for k, c in enumerate(certs) if c['t_clear'] != '0' for b in range(c['net']['nbus'])]


def trajectory(a):
    from fractions import Fraction as F
    k, bus, c = a
    net, tc = c['net'], float(F(c['t_clear']))
    g = grid.Grid(net['name'],float(F(net['load'])),imax=[float(F(x)) for x in net['Imax']])
    pair = lambda x: complex(float(F(x[0])),float(F(x[1])))
    mat = lambda z: np.array([[complex(a,b)/2**64 for a,b in row] for row in z])
    rot = complex(11,60)/61
    i = np.array(list(map(pair,c['iota_pre'])))/rot
    v = mat(c['Z_pre'])@i
    Y = np.diag([pair(z) for z in net['shunt']])
    for a,b,r,x,t in net['branch']:
        h = np.zeros(g.nb)
        h[a],h[b] = 1/float(F(t)),-1
        Y += np.outer(h,h)/pair([r,x])
    B = np.eye(g.nb)[:,g.gb]
    Y[bus] = np.eye(g.nb)[bus]
    B[bus] = 0
    clamp = np.linalg.solve(Y,B)[g.gb]
    spec = dict(initial=v+.2*rot*i/np.array(g.S), cset=list(map(pair,c['setpoints'])),
                Z=[clamp,mat(c['Z_post'])])
    rows,peak = grid.simulate(g,i,v,[(tc,(),(bus,math.inf),None),(.6+tc,tuple(c['trip']),None,None)],
                              dict(grid.TUNED['spro_nofilter'],gam=float(F(c['gamma']))),
                              'dae',h=2.5e-5,certified=spec)
    keep = []
    for r in rows:
        tick = round(10000*(r[0]-tc))
        if tick >= 0 and (tick%500==0 or (tick<=400 and tick%50==0)):
            keep.append([round(r[0],6)]+[round(z,11) for q in range(g.n) for z in
                         (r[5+7*q],r[4+7*q],r[1+7*q],r[7+7*q])])
    return dict(certificate=k,bus=bus,peak=peak,rows=keep)


def execute(lib, dest, extended=False, traces_only=False):
    grid.load_kernel(str(lib))
    certs = json.loads(Path('certificates.json').read_text())['certificates']
    with Pool(min(14,os.cpu_count() or 1),initializer=grid.load_kernel,initargs=(str(lib),)) as pool:
        tr = pool.map(trajectory,[(k,b,certs[k]) for k,b in trajectory_jobs(certs)],chunksize=2)
        (dest/'trajectories.json').write_text(json.dumps(tr,allow_nan=False))
        if traces_only:
            return
        J = jobs(extended)
        skip = [(j[0],False,False,None,None,False,False) for j in J if j[1] is None]
        R = pool.map(run,[j for j in J if j[1] is not None],chunksize=2)
    report = summarise(R+skip)
    report['settings'] = grid.TUNED
    report['jobs'] = len(R)
    print(json.dumps(report,allow_nan=False))
    (dest/'report.json').write_text(json.dumps(report,indent=2,sort_keys=True,allow_nan=False)+'\n')


if __name__ == '__main__':
    execute(Path(sys.argv[1]).resolve(),Path(sys.argv[2]),'--extended' in sys.argv,'--traces' in sys.argv)
