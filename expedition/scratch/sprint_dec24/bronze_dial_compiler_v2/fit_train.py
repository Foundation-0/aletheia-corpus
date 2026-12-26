"""Fit both laws on training rows only and freeze them. Opens no holdout, sweep or isolation timing."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import hashlib
import json
from multiprocessing import Pool
from common import FIT_N, HERE, medians, need, programs, verify_inputs
import model

# Multi-start grid around datasheet scales: LDS.128 occupancy 512B/(43..128 B/clk), Step-0 dependent-load latency 23
# cycles and above, drain 512B/(32 B/clk). The copy latency start closes the measured one-tile round trip.
START_S = [(8 * o, 8 * s, 8 * (270 - 4 * o), 8 * 16) for o in (4, 6, 8, 10, 12) for s in (23, 32)]
START_T = [(8 * c, 8 * 323, 8 * 64) for c in (320, 386)]


def search(job):
    return model.fit(*job)


def best(law, data, starts):
    with Pool(6) as pool:
        res = pool.map(search, [(law, data, s) for s in starts], chunksize=1)
    return min(res, key=lambda r: (r[1], r[0]))


def main():
    verify_inputs()
    ps = programs()
    tapes = model.load_tapes('sass_tapes_main.txt.gz')
    fit36 = [p for p in ps if p['arm'] == 'static' and p['n'] in FIT_N]
    depth = [p for p in ps if p['arm'] == 'depth']
    need(len(fit36) == 36 and {p['n'] for p in depth} == {64}, 'training split')
    med = medians({p['kernel'] for p in fit36 + depth})
    out = {}
    for name, rows in (('primary_fit36', fit36), ('secondary_fit36_plus_depth', fit36 + depth)):
        uniq = {p['kernel']: p for p in rows}
        ds = [(tapes[k], med[k]) for k in sorted(uniq)]
        th, v = best(model.law_s, ds, START_S)
        out[name] = {'law_S_eighth_cycles': th, 'loss': round(v, 8), 'kernels': len(ds)}
    uniq = {p['kernel']: p for p in fit36}
    dt = [(model.deps(uniq[k]['ops']), med[k]) for k in sorted(uniq)]
    th, v = best(model.law_t, dt, START_T)
    out['law_T_fit36'] = {'law_T_eighth_cycles': th, 'loss': round(v, 8), 'kernels': len(dt)}
    sha = {f: hashlib.sha256((HERE / f).read_bytes()).hexdigest()
           for f in ('model.py', 'common.py', 'fit_train.py', 'sass_tapes_main.txt.gz', 'sass_tapes_iso.txt.gz')}
    out['sha256'] = sha
    (HERE / 'frozen_fit.json').write_text(json.dumps(out, indent=1, sort_keys=True) + '\n')
    print(json.dumps(out, indent=1, sort_keys=True))


if __name__ == '__main__':
    main()
