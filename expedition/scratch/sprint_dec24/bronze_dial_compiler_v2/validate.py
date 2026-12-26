"""Score the frozen laws. Usage: validate.py  (writes results.json, predictions_v2.csv; deterministic stdout)."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import csv
import hashlib
import json
import random
from collections import defaultdict
from fractions import Fraction as F
from statistics import median
from common import FIT_N, HERE, T0, medians, need, programs, rows, verify_inputs
import model

U = model.U


def pct(x):
    return f'{float(100 * x):.3f}'


def stats(err):
    s = sorted(err)
    return dict(n=len(s), median=median(s), p90=s[(90 * len(s) + 99) // 100 - 1], p95=s[(95 * len(s) + 99) // 100 - 1], max=s[-1])


def reversals(cells):
    """cells: {cell: [(pred, meas, name)]}; strict prediction overturned by more than 3 %."""
    strict, bad = 0, []
    for cell, xs in sorted(cells.items()):
        for a in xs:
            for b in xs:
                if a[0] < b[0]:
                    strict += 1
                    if 100 * a[1] > 103 * b[1]:
                        bad.append((cell, a[2], b[2], F(a[1], b[1]) - 1))
    return strict, bad


def main():
    print('inputs pinned', verify_inputs())
    fz = json.loads((HERE / 'frozen_fit.json').read_text())
    for name, dig in fz['sha256'].items():
        need(hashlib.sha256((HERE / name).read_bytes()).hexdigest() == dig, 'frozen file changed ' + name)
    prereg = (HERE / 'PREREGISTRATION.md').read_text()
    need(hashlib.sha256((HERE / 'frozen_fit.json').read_bytes()).hexdigest() in prereg, 'prereg does not pin the fit')
    thetas = {'S_primary': (model.law_s, fz['primary_fit36']['law_S_eighth_cycles']),
              'S_secondary': (model.law_s, fz['secondary_fit36_plus_depth']['law_S_eighth_cycles']),
              'T_closed_form': (model.law_t, fz['law_T_fit36']['law_T_eighth_cycles'])}
    ps = programs()
    tapes = model.load_tapes('sass_tapes_main.txt.gz')
    med = medians({p['kernel'] for p in ps})
    train = {p['kernel'] for p in ps if p['arm'] == 'depth' or p['arm'] == 'static' and p['n'] in FIT_N}
    H = [p for p in ps if p['arm'] == 'static' and p['n'] not in FIT_N]
    hk = {p['kernel'] for p in H}
    need(len(H) == 186 and not hk & train, 'split leak')
    fence = [p for p in ps if p['arm'] == 'fence' and p['n'] not in FIT_N]
    sweep = [p for p in ps if p['arm'] == 'sweep']
    W = [p for p in sweep if p['kernel'] not in train | hk]
    sets = {'H_static_holdout': H, 'F_fence_holdout': [p for p in fence if p['kernel'] not in train],
            'W_sweep_excl_N64': [p for p in W if p['n'] != 64], 'W_sweep_N64': [p for p in W if p['n'] == 64],
            'train_fit36': [p for p in ps if p['arm'] == 'static' and p['n'] in FIT_N]}
    pred = {tag: {} for tag in thetas}
    for p in ps:
        for tag, (law, th) in thetas.items():
            if p['kernel'] not in pred[tag]:
                pred[tag][p['kernel']] = law(tapes[p['kernel']] if law is model.law_s else model.deps(p['ops']), th)
    err = {tag: {k: F(v, U) / F(med[k]) - 1 for k, v in d.items()} for tag, d in pred.items()}
    out = {}
    for tag in thetas:
        for sname, xs in sets.items():
            st = stats([abs(err[tag][p['kernel']]) for p in xs])
            cells = defaultdict(list)
            for p in xs:
                cells[p['n'], p['b']].append((pred[tag][p['kernel']], med[p['kernel']], f"{p['order']}{p['param']}"))
            strict, bad = reversals(cells)
            worst = max(xs, key=lambda p: abs(err[tag][p['kernel']]))
            out[f'{tag}/{sname}'] = dict(n=st['n'], reversals=len(bad), strict_pairs=strict,
                                        **{k + '_pct': pct(st[k]) for k in ('median', 'p90', 'p95', 'max')},
                                        worst=f"N={worst['n']} B={worst['b']} {worst['order']}{worst['param']} {pct(err[tag][worst['kernel']])}%",
                                        reversed_pairs=[f'N={c[0]} B={c[1]} {a}<{b} by {pct(x)}%' for c, a, b, x in bad])
            o = out[f'{tag}/{sname}']
            print(f"{tag:14s} {sname:18s} n={o['n']:4d} median={o['median_pct']} p90={o['p90_pct']} p95={o['p95_pct']} "
                  f"max={o['max_pct']} rev={o['reversals']}/{o['strict_pairs']} worst {o['worst']}")
            for line in o['reversed_pairs'][:6]:
                print('    reversal', line)
    # Matched permutation nulls on the static holdout, primary law.
    rng = random.Random(20261226)
    base = median(abs(err['S_primary'][p['kernel']]) for p in H)
    for label, key in (('within_N', lambda p: p['n']), ('within_N_B', lambda p: (p['n'], p['b']))):
        groups = defaultdict(list)
        for p in H:
            groups[key(p)].append((pred['S_primary'][p['kernel']] / U, float(med[p['kernel']])))
        vals = []
        for _ in range(2000):
            e = []
            for g in groups.values():
                t = [x[1] for x in g]
                rng.shuffle(t)
                e.extend(abs(a[0] / b - 1) for a, b in zip(g, t))
            vals.append(median(e))
        vals.sort()
        hits = sum(v <= float(base) for v in vals)
        out['null/' + label] = dict(median_pct=f'{100 * vals[1000]:.3f}', min_pct=f'{100 * vals[0]:.3f}', p=f'{(hits + 1) / 2001:.6f}')
        print('null', label, out['null/' + label])
    # Isolation kernels: other widths, never fitted.
    iso_t, acc = model.load_tapes('sass_tapes_iso.txt.gz'), defaultdict(list)
    for x in rows('isolation/samples.csv'):
        if x['phase'] == 'shuffle':
            acc[int(x['kernel'])].append(int(x['cycles']))
    keys = [(n, r, w, o) for n in range(72, 85) for r, w in [(1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (4, 3), (4, 4)] for o in ('batch6', 'lag3')]
    need(len(iso_t) == len(keys) == len(acc) == 182 and all(len(v) == 31 for v in acc.values()), 'isolation coverage')
    for tag in ('S_primary', 'S_secondary'):
        cells, e = defaultdict(list), {}
        for uid, (n, r, w, o) in enumerate(keys):
            y, m = model.law_s(iso_t[uid], thetas[tag][1]), median(acc[uid])
            e[uid] = abs(F(y, U) / m - 1)
            cells[n, r, w].append((y, m, o))
        st = stats(e.values())
        strict, bad = reversals(cells)
        wu = max(e, key=e.get)
        out[tag + '/I_isolation'] = dict(n=st['n'], reversals=len(bad), strict_pairs=strict, worst=str(keys[wu]),
                                         **{k + '_pct': pct(st[k]) for k in ('median', 'p90', 'p95', 'max')})
        print(tag, 'I_isolation', out[tag + '/I_isolation'])
        for c, a, b, x in bad[:6]:
            print('    reversal', c, a, '<', b, pct(x) + '%')
    # Where does the primary law break? Error by order family and depth on H.
    fam = defaultdict(list)
    for p in H:
        fam[p['order'], p['param']].append(err['S_primary'][p['kernel']])
    print('H signed median % by order:', ' '.join(f'{o}{k}:{pct(median(v))}' for (o, k), v in sorted(fam.items())))
    h, w = out['S_primary/H_static_holdout'], out['S_primary/W_sweep_excl_N64']
    gates = {'G1_H_median_below_2pct': base < F(2, 100), 'G2_H_zero_reversals': h['reversals'] == 0,
             'G3_W_median_below_2pct_and_zero_reversals': float(w['median_pct']) < 2 and w['reversals'] == 0}
    out['gates'] = gates
    print('GATES', gates)
    (HERE / 'results.json').write_text(json.dumps(out, indent=1, sort_keys=True) + '\n')
    with (HERE / 'predictions_v2.csv').open('w', newline='') as fh:
        wr = csv.writer(fh, lineterminator='\n')
        wr.writerow('arm id n b order param kernel measured S_primary S_secondary T_closed_form signed_pct_primary'.split())
        for p in ps:
            k = p['kernel']
            wr.writerow([p['arm'], p['id'], p['n'], p['b'], p['order'], p['param'], k, med[k],
                         *(f'{pred[t][k] / U:.3f}' for t in thetas), pct(err['S_primary'][k])])
    return 0


if __name__ == '__main__':
    sys.exit(main())
