"""Reproduces every number in FINDINGS.md: python3 -I -B run_all.py   (needs numpy, scipy, g++; 4 workers)"""
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[_v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
try:
    import numpy as np
    import scipy.sparse.linalg  # noqa: F401
except ImportError:
    sys.exit('run_all.py needs an interpreter with numpy and scipy; this one is ' + sys.executable)
import json
import multiprocessing as mp
import shutil
import subprocess
import tempfile
import bloch
import geom
from kfield import weight_rule, toughness, S3

KINDS = {'triangular': ('tri', 1, 1.0), 'kagome': ('kagome', 2, 0.0), 'hexagonal': ('hex', 3, 0.0),
         'braced 0.1': ('kagome', 2, 0.1), 'braced 0.2': ('kagome', 2, 0.2), 'every third 0.1': ('line', 3, 0.1)}
DUCTILE = dict(tension=(1.0, .004, .02, .05, .02, 1), compression=(1.0, .002, .01, .2, .02, 1))


def setup(name, rho):
    kind, m, w = KINDS[name]
    rule = weight_rule(kind, m, w)
    P, A, S = bloch.cell(rule, m)
    return rule, m, P, A, S, bloch.thickness_for(P, A, S, rho)


def task_cell(name, rho):
    """geometry record, moduli, first buckling strain"""
    rule, m, P, A, S, T = setup(name, rho)
    St = [(a, b, c, w * T) for a, b, c, w in S]
    M = bloch.moduli(bloch.Frame(P, A, St).homogenise()[0])
    F2 = bloch.Frame(P, A, St, 2)
    return dict(key=f'{name}@{rho}', name=name, rho=rho, rho_centreline=bloch.nominal(A, S) * T, period=m,
                T=T, nodes=P.tolist(), cell=A.tolist(), struts=[[a, b, c[0], c[1], t] for a, b, c, t in St],
                E=M['Ex'], nu=M['nu'], iso=M['iso'], E_HS=M['Ex'] / bloch.hs_young(rho),
                buckling=min(F2.buckling_strain(0), F2.buckling_strain(1)))


def task_K(name, rho, R, tip, jitter, missing, seed):
    """toughness in units sigma_f sqrt(L), L = strut length of the load-bearing lattice; the crack tip sits in
    triangle number `tip` of the period (for kagome types 0 = inside a triangle, 1 = inside a hexagon)"""
    rule, m, P, A, S, T = setup(name, rho)
    h = 1 / m if KINDS[name][0] == 'line' else 1.0
    M = bloch.moduli(bloch.Frame(P, A, [(a, b, c, w * T) for a, b, c, w in S]).homogenise()[0])
    return toughness(rule, h, T * h, M['Ex'], M['nu'], R, ((tip + 0.5) * h, S3 / 6 * h), 2.0,
                     jitter=jitter, missing=missing, seed=seed)


def task_damage(name, rho, missing, jitter):
    rule, m, P, A, S, T = setup(name, rho)
    return bloch.damaged(rule, 12, T, missing, jitter, 8)


def task_specimen(name, rho, mode, notched, n, ne, exe):
    rule, m, P, A, S, T = setup(name, rho)
    L = 1 / 0.0296
    g = geom.specimen(rule, L, n, n, T * L)
    if notched:
        g = geom.crack(g, g['W'] / 2 - 1.3 * L * n / 8, g['W'] / 2 + 1.3 * L * n / 8, g['H'] / 2 + 0.11 * L)
    h, failed = geom.run(geom.solver_input(g, mode, DUCTILE[mode], (0.10, 5e-4, 4e-3, 1e-4, .04, 1e-8, 1500), ne), exe)
    return dict(geom.summary(h, g, rho, DUCTILE[mode][1]), failed=failed)


def worst(out, name, rho, R, *defects):
    """lowest value over all crack tip positions, plus the per-position list"""
    v = [out[('task_K', name, rho, R, k) + defects] for k in range(KINDS[name][1])]
    return dict(K_first=min(x['K_first'] for x in v), K_heavy=min(x['K_heavy'] for x in v), K_two=min(x['K_two'] for x in v),
                complete=all(x['complete'] for x in v), K_tips=[[x['K_heavy'], x['K_two']] for x in v])


def call(job):
    return job, globals()[job[0]](*job[1:])


def main():
    t0 = time.time()
    if not shutil.which('g++'):
        sys.exit('run_all.py needs g++')
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, 'lattice_solver')
        subprocess.run(['g++', '-O3', '-march=native', '-ffast-math', '-fopenmp-simd', '-std=c++20', '-w', '-o', exe,
                        os.path.join(HERE, 'lattice_solver.cpp')], check=True)
        full = [(n, r) for n in KINDS for r in (0.1, 0.05, 0.03) if r == 0.1 or n != 'every third 0.1']
        five = [n for n in KINDS if n != 'every third 0.1']
        size = lambda n: (6.0, 12.0) if n == 'every third 0.1' else (32.0, 64.0) if n == 'kagome' else (16.0, 32.0)
        jobs = [('task_K', n, r, R, k, 0.0, 0.0, 0) for n, r in full[::-1] for R in size(n)[::-1] for k in range(KINDS[n][1])]
        jobs += [('task_specimen', n, 0.1, mode, nt, k, e, exe) for n in five
                 for mode, nt, k, e in (('tension', 0, 8, 3), ('tension', 1, 8, 3), ('tension', 1, 16, 3),
                                        ('compression', 0, 8, 3), ('compression', 0, 8, 5))]
        jobs += [('task_cell', n, r) for n, r in full]
        jobs += [('task_K', n, 0.1, 12.0, k, 0.05, 0.02, s) for n in five[:2] + five[3:] for s in range(1, 9)
                 for k in range(KINDS[n][1])]
        jobs += [('task_damage', n, 0.1, q, 0.05) for n in five for q in (0.0, 0.01, 0.02, 0.05)]
        with mp.get_context('spawn').Pool(4) as pool:
            out = dict(pool.imap_unordered(call, jobs, chunksize=1))
        t1 = time.time()
        cells = []
        for n, r in full:
            c = out[('task_cell', n, r)]
            k = [worst(out, n, r, R, 0.0, 0.0, 0) for R in size(n)]
            cells.append(dict(c, K_heavy=k[1]['K_heavy'], K_two=k[1]['K_two'], K_first=k[1]['K_first'],
                              complete=k[1]['complete'], K_tips=k[1]['K_tips'], K_small_patch=[k[0]['K_heavy'], k[0]['K_two']]))
        print('1. Pareto table. K is in units sigma_f rho sqrt(L); L = load-bearing strut length, same for all rows.')
        print('   Each K is the lowest over all crack tip positions in the period.')
        print('   K_t = same K_heavy in units sigma_f rho sqrt(T), T = thickest strut.  [..] = value on the half-size patch')
        print('   lattice          rho   E/E_HS  E/(rho E_s)  K_first  K_heavy        K_two          K_t    buckling strain')
        for c in cells:
            r = c['rho']
            print(f"   {c['name']:15s} {r:.2f}  {c['E_HS']:.4f}  {c['E'] / r:.4f}       {c['K_first'] / r:.3f}    "
                  f"{c['K_heavy'] / r:.3f} [{c['K_small_patch'][0] / r:.3f}]  {c['K_two'] / r:.3f} [{c['K_small_patch'][1] / r:.3f}]  "
                  f"{c['K_heavy'] / r / c['T'] ** .5:.2f}   {c['buckling']:.2e}{'' if c['complete'] else '  (two-cell advance not reached)'}")
        print('   By tip position at rho 0.10 (inside triangle | inside hexagon), K_heavy and K_two:')
        for c in cells:
            if c['rho'] == 0.1 and c['period'] == 2:
                print(f"   {c['name']:15s} " + ' | '.join(f'{a / .1:.3f} {b / .1:.3f}' for a, b in c['K_tips']))
        print('\n2. Damage at rho = 0.10, 8 random cells: E/E_intact, mean (worst), thickness scatter 5% plus missing struts')
        dmg = {}
        for n in five:
            dmg[n] = [out[('task_damage', n, 0.1, q, 0.05)] for q in (0.0, 0.01, 0.02, 0.05)]
            print(f"   {n:11s} " + '  '.join(f'{q}%: {a:.3f} ({b:.3f})' for q, (a, b) in zip((0, 1, 2, 5), dmg[n])))
        print('   K_heavy with 5% scatter and 2% missing, 8 seeds: mean, min, max')
        dk = {}
        for n in five[:2] + five[3:]:
            v = np.array([worst(out, n, 0.1, 12.0, 0.05, 0.02, s)['K_heavy'] for s in range(1, 9)]) / 0.1
            dk[n] = [float(v.mean()), float(v.min()), float(v.max())]
            print(f'   {n:11s} {v.mean():.3f} {v.min():.3f} {v.max():.3f}')
        print('\n3. Elastoplastic specimens at rho = 0.10 (peak and energy in units sigma_y rho; ledger = energy balance error)')
        spec = []
        for n in five:
            for mode, nt, k, e in (('tension', 0, 8, 3), ('tension', 1, 8, 3), ('tension', 1, 16, 3),
                                   ('compression', 0, 8, 3), ('compression', 0, 8, 5)):
                d = out[('task_specimen', n, 0.1, mode, nt, k, e, exe)]
                spec.append(dict(d, name=n, mode=mode, notched=nt, cells=k, elements=e))
                print(f"   {n:11s} {mode:11s} notch {nt} {k:2d}x{k:<2d} elem {e}: E/E_HS {d['E'] / bloch.hs_young(.1):.3f}  peak {d['peak']:.3f}"
                      f"  energy {d['sea']:.4f}  end strain {d['end']:.3f}  ledger {d['ledger']:+.3f}{'  NOT CONVERGED' if d['failed'] else ''}")
        path = os.path.join(tmp, 'results.json')
        data = dict(cells=cells, damaged_stiffness=dmg, damaged_toughness=dk, specimens=spec)
        with open(path, 'w') as f:
            json.dump(data, f, indent=1, sort_keys=True)
        print(f'\n   engine time {t1 - t0:.1f} s\n\n4. Independent verifier', flush=True)
        flags = ['-I', '-B'] + ['-O'] * sys.flags.optimize + ['-W' + w for w in sys.warnoptions]
        rc = subprocess.run([sys.executable, *flags, os.path.join(HERE, 'independent_verifier.py'), path]).returncode
        if '--write' in sys.argv:
            shutil.copy(path, os.path.join(HERE, 'results.json'))
    print(f'total time {time.time() - t0:.1f} s')
    print('ALL CHECKS PASSED' if rc == 0 else 'VERIFIER FAILED')
    return rc


if __name__ == '__main__':
    sys.exit(main())
