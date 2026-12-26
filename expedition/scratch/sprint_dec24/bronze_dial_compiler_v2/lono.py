"""Leave one N out over the 222 static probes: refit the laws on the other sizes, predict the left-out size."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import json
from fractions import Fraction as F
from multiprocessing import Pool
from statistics import median
from common import HERE, medians, programs, verify_inputs
import model


def fold(job):
    n, train_s, test_s, train_t, test_t, s0, t0 = job
    ths, _ = model.fit(model.law_s, train_s, s0, steps=(8, 2, 1))
    tht, _ = model.fit(model.law_t, train_t, t0, steps=(8, 2, 1))
    es = [F(model.law_s(p, ths), model.U) / F(t) - 1 for p, t in test_s]
    et = [F(model.law_t(p, tht), model.U) / F(t) - 1 for p, t in test_t]
    return n, ths, tht, es, et


def main():
    verify_inputs()
    fz = json.loads((HERE / 'frozen_fit.json').read_text())
    s0, t0 = fz['primary_fit36']['law_S_eighth_cycles'], fz['law_T_fit36']['law_T_eighth_cycles']
    ps = [p for p in programs() if p['arm'] == 'static']
    med, tapes = medians({p['kernel'] for p in ps}), model.load_tapes('sass_tapes_main.txt.gz')
    jobs = []
    for n in sorted({p['n'] for p in ps}):
        tr = {p['kernel']: p for p in ps if p['n'] != n}
        te = [p for p in ps if p['n'] == n]
        jobs.append((n, [(tapes[k], med[k]) for k in sorted(tr)], [(tapes[p['kernel']], med[p['kernel']]) for p in te],
                     [(model.deps(tr[k]['ops']), med[k]) for k in sorted(tr)], [(model.deps(p['ops']), med[p['kernel']]) for p in te], s0, t0))
    with Pool(5) as pool:
        res = pool.map(fold, jobs[::-1], chunksize=1)[::-1]
    out, alls, allt = {}, [], []
    for n, ths, tht, es, et in res:
        a, b = [abs(x) for x in es], [abs(x) for x in et]
        alls += a
        allt += b
        out[str(n)] = dict(law_S=ths, law_T=tht, S_median_pct=f'{float(100 * median(a)):.3f}', S_max_pct=f'{float(100 * max(a)):.3f}',
                           T_median_pct=f'{float(100 * median(b)):.3f}', T_max_pct=f'{float(100 * max(b)):.3f}')
        print(f'N={n}', out[str(n)])
    out['all'] = dict(S_median_pct=f'{float(100 * median(alls)):.3f}', S_max_pct=f'{float(100 * max(alls)):.3f}',
                      T_median_pct=f'{float(100 * median(allt)):.3f}', T_max_pct=f'{float(100 * max(allt)):.3f}')
    print('all', out['all'])
    (HERE / 'lono.json').write_text(json.dumps(out, indent=1, sort_keys=True) + '\n')


if __name__ == '__main__':
    main()
