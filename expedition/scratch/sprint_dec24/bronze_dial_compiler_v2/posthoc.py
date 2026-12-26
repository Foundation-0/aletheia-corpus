"""Descriptive checks written AFTER the holdout was opened. Nothing here votes in a preregistered gate."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import json
from collections import defaultdict
from fractions import Fraction as F
from statistics import median
from common import FIT_N, HERE, medians, programs, rows, verify_inputs
import model


def main():
    verify_inputs()
    fz = json.loads((HERE / 'frozen_fit.json').read_text())
    S, S2 = fz['primary_fit36']['law_S_eighth_cycles'], fz['secondary_fit36_plus_depth']['law_S_eighth_cycles']
    T = fz['law_T_fit36']['law_T_eighth_cycles']
    ps = programs()
    tapes = model.load_tapes('sass_tapes_main.txt.gz')
    H = {p['id']: p for p in ps if p['arm'] == 'static' and p['n'] not in FIT_N}
    dep64 = {p['b']: p for p in ps if p['arm'] == 'depth' and p['order'] == 'lag' and p['param'] == 0 and p['read'] == p['sink'] == 2048}
    small = {p['b']: p for p in ps if p['arm'] == 'depth' and p['order'] == 'lag' and p['param'] == 0 and p['read'] == 512}
    t16 = {p['param']: p for p in ps if p['arm'] == 'static' and p['n'] == 16 and p['b'] == 16 and p['order'] == 'lag'}
    naive = {p['n']: p for p in ps if p['arm'] == 'static' and p['b'] == 1}
    med = medians({p['kernel'] for p in [*H.values(), *dep64.values(), *small.values(), *t16.values(), *naive.values()]})

    hold = F(med[naive[64]['kernel']] - med[naive[16]['kernel']], 48)
    drain = F(med[dep64[16]['kernel']] - med[t16[16]['kernel']], 48)
    print(f'direct slopes: round trip {float(hold):.3f}, drain {float(drain):.3f} cycles/tile, ratio {float(hold / drain):.4f}, '
          f'B_sat = {-(-hold // drain)}; {float(2048 / drain):.2f} bytes/cycle')
    print(f'law T fitted ratio L/g = {T[1] / T[2]:.4f} -> ceil {-(-T[1] // T[2])} (a compromise drain, so it misplaces the integer knee)')
    print('N=64 lag depth: measured | law S | law T')
    for b in range(1, 17):
        p = dep64[b]
        print(f"  {b:2d} {med[p['kernel']]:6d} | {model.law_s(tapes[p['kernel']], S) / 8:8.1f} | {model.law_t(model.deps(p['ops']), T) / 8:8.1f}"
              f"   512-byte tiles {med[small[b]['kernel']]:6d}")

    # The same 404 pairs the Step-0B planner was judged on.
    pairs = [x for x in rows('pairs.csv') if x['arm'] == 'static']
    for tag, f in (('S_primary', lambda p: model.law_s(tapes[p['kernel']], S)), ('S_secondary', lambda p: model.law_s(tapes[p['kernel']], S2)),
                   ('T', lambda p: model.law_t(model.deps(p['ops']), T))):
        pr = {i: f(p) for i, p in H.items()}
        wrong = tie = 0
        for x in pairs:
            a, b = int(x['faster_id']), int(x['slower_id'])
            ta, tb = med[H[a]['kernel']], med[H[b]['kernel']]
            if ta > tb:
                a, b, ta, tb = b, a, tb, ta
            if 100 * tb > 103 * ta:
                wrong += pr[a] > pr[b]
                tie += pr[a] == pr[b]
        cells, blind = defaultdict(list), 0
        for i, p in H.items():
            cells[p['n'], p['b']].append(i)
        for c in cells.values():
            for i in c:
                for j in c:
                    blind += i < j and pr[i] == pr[j] and 100 * max(med[H[i]['kernel']], med[H[j]['kernel']]) > 103 * min(med[H[i]['kernel']], med[H[j]['kernel']])
        print(f'{tag:12s} Step-0B pairs {len(pairs)}: wrong by >3% {wrong}, tied while >3% apart {tie}; all H ties that differ by >3%: {blind}')
    # Law T with constants read straight off training medians: first tile 386, the two slopes above. No optimizer.
    one = med[naive[1]['kernel']]
    raw = (int(8 * one), round(8 * hold), round(8 * drain))
    pr = {i: model.law_t(model.deps(p['ops']), raw) for i, p in H.items()}
    er = sorted(abs(F(pr[i], 8) / med[p['kernel']] - 1) for i, p in H.items())
    rev = strict = tied = 0
    for i, p in H.items():
        for j, q in H.items():
            if (p['n'], p['b']) == (q['n'], q['b']):
                ti, tj = med[p['kernel']], med[q['kernel']]
                strict += pr[i] < pr[j]
                rev += pr[i] < pr[j] and 100 * ti > 103 * tj
                tied += i < j and pr[i] == pr[j] and 100 * max(ti, tj) > 103 * min(ti, tj)
    print(f'law T, direct constants {[x / 8 for x in raw]}: H median {float(100 * median(er)):.3f}% p90 {float(100 * er[167]):.3f}% '
          f'max {float(100 * er[-1]):.3f}% reversals {rev}/{strict} ties >3% apart {tied}')
    fam = defaultdict(list)
    for p in H.values():
        fam[p['order'], p['param']].append(F(model.law_t(model.deps(p['ops']), T), 8) / med[p['kernel']] - 1)
    print('law T signed median % by order:', ' '.join(f'{o}{k}:{float(100 * median(v)):.2f}' for (o, k), v in sorted(fam.items())))
    for n in (96, 120):
        a, b = (next(p for p in H.values() if p['n'] == n and p['b'] == 6 and p['order'] == 'lag' and p['param'] == d) for d in (5, 6))
        pa, pb = (model.law_s(tapes[p['kernel']], S) / 8 for p in (a, b))
        print(f"law S reversal N={n} B=6: predicted lag5 {pa:.1f} < lag6 {pb:.1f} ({100 * (pb / pa - 1):.2f}%), measured {med[a['kernel']]} > {med[b['kernel']]}")


if __name__ == '__main__':
    main()
