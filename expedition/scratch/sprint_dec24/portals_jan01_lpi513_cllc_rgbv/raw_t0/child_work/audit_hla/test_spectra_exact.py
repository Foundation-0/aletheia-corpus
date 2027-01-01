#!/usr/bin/env python3
"""INDEPENDENT exact-arithmetic (Fraction) audit of worlds/spectra claims.

Re-verifies, with my own code and exact rational arithmetic parsed from the
bundled decimal strings:
  A. library structure counts (2083 geo / 740 plants / 2 coarse / 2077 limited)
  B. all 4 minimum_proof.json dual certificates (recipe validity, fit within
     eps=0.005, dual feasibility over the FULL 2817-spectrum library,
     minimum == plant fraction == claimed fraction, grain.csv cross-check)
  C. all 26 audit.json mixture reconstructions + linear upper-bound formula
     (headline: max maple mimicry 95.9% -> 43.4%)
  D. per-item CSV metrics: pairs.csv argmin, heldout_pairs.csv sums,
     transfer.csv median, triple_witnesses.json certificate
Every check prints PASS/FAIL explicitly; exit nonzero on any failure.
No bare asserts. Exact Fractions throughout (float noise reported exactly).
"""
import csv, gzip, json, sys
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

ROOT = Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi513_cllc_rgbv/raw_t0/hla/worlds/spectra')
FAILS = []

def check(name, ok, detail=''):
    print(('PASS' if ok else 'FAIL'), name, detail)
    if not ok:
        FAILS.append(name)

def load_json(name):
    # parse_float=Fraction: exact decimal value of every JSON number
    return json.loads((ROOT / name).read_text(encoding='utf-8'), parse_float=F)

def table(name):
    with (ROOT / name).open(encoding='utf-8', newline='') as s:
        return list(csv.DictReader(s))

# ---- load band-averaged spectra exactly ----
with gzip.open(ROOT / 'bands.csv.gz', 'rt', encoding='utf-8') as stream:
    records = list(csv.reader(stream))
grid = [int(x) for x in records[0][1:]]
spectra = {}
for row in records[1:]:
    spectra[row[0]] = [F(v) for v in row[1:]]

EPS = F(1, 200)  # 0.005 absolute reflectance tolerance
TOL = F(1, 10**9)  # float-noise tolerance for stored decimal round-trips

# ---- A. library structure ----
check('A1 grid is 450..1000 step 10', grid == list(range(450, 1001, 10)), f'n={len(grid)}')
check('A2 spectra count == 2862', len(spectra) == 2862, f'got {len(spectra)}')
geo = [k for k in spectra if k[:2] in ('UM', 'EM', 'ER')]
plants = [k for k in spectra if k[:2] in ('UV', 'EV')]
coarse = [k for k in geo if '.ts-10a.' in k and '.coarse.' in k]
limited = [k for k in geo if '.ts-10a.' not in k]
check('A3 geo==2083 plants==740 coarse==2 limited==2077',
      (len(geo), len(plants), len(coarse), len(limited)) == (2083, 740, 2, 2077),
      f'got {(len(geo), len(plants), len(coarse), len(limited))}')
rng_ok = all(len(r) == len(grid) and min(r) >= 0 and max(r) <= F(100000001, 100000000)
             for r in spectra.values())
check('A4 all spectra length 56, values in [0, 1.00000001]', rng_ok)
MAPLE = 'UV|Maple_Leaves_DW92-1_BECKa'
check('A5 maple spectrum present', MAPLE in spectra)

def sel(values, channels):
    return [values[grid.index(b)] for b in channels]

def mix_exact(weights):
    """Exact mixture over the full 56-band grid."""
    out = [F(0)] * len(grid)
    for key, w in weights.items():
        row = spectra[key]
        for i in range(len(grid)):
            out[i] += row[i] * w
    return out

def maxdiff(a, b):
    return max(abs(x - y) for x, y in zip(a, b))

# ---- B. minimum_proof.json dual certificates ----
proofs = load_json('minimum_proof.json')
check('B0 four proofs present', len(proofs) == 4, f'got {len(proofs)}')
library = limited + plants
headline = []
for pi, proof in enumerate(proofs):
    tag = f'B{pi+1} [{proof["instrument"]} {len(proof["bands"])} bands]'
    name = proof['instrument']
    target = next(k for k in coarse if name.lower() in k)
    channels = proof['bands']
    w = proof['weights']
    offset = proof['intercept']
    recipe = proof['recipe']
    # recipe validity
    keys_ok = set(recipe) <= set(library)
    nonneg = all(v >= 0 for v in recipe.values())
    ssum = sum(recipe.values(), F(0))
    check(tag + ' recipe keys in library, weights >= 0', keys_ok and nonneg)
    check(tag + ' recipe weights sum to 1 (exact dev reported)', abs(ssum - 1) <= TOL,
          f'exact sum-1 = {float(ssum - 1):.3e}')
    # fit vs measured at the proof bands
    fit = sel(mix_exact(recipe), channels)
    measured = sel(spectra[target], channels)
    d_fit_meas = maxdiff(fit, measured)
    excess = d_fit_meas - EPS
    # The LP-optimal recipe saturates the 0.005 tolerance at (nearly) every
    # band; the exact excess over 1/200 is pure decimal/binary64 round-off
    # in the stored band averages (<= ~1.3e-16). check.py absorbs this with
    # its eps + 1e-7 slack. We report the exact excess and allow <= 1e-12.
    check(tag + ' recipe fit within eps of measured (boundary-saturating; exact excess reported)',
          excess <= F(1, 10**12), f'exact max|fit-measured|-eps = {float(excess):.3e}')
    d_fit_stored = maxdiff(fit, proof['fit'])
    d_meas_stored = maxdiff(measured, proof['measured'])
    check(tag + ' stored fit/measured match exact recomputation',
          d_fit_stored <= TOL and d_meas_stored <= TOL,
          f'max dev fit={float(d_fit_stored):.3e} measured={float(d_meas_stored):.3e}')
    # dual feasibility over the FULL library (my own loop, exact)
    worst_geo = None  # max of (offset + w.s) over geology (must be <= 0)
    worst_plant = None  # max of (offset + w.s - 1) over plants (must be <= 0)
    for key in library:
        val = offset + sum(wi * si for wi, si in zip(w, sel(spectra[key], channels)))
        if key in plants:
            excess = val - 1
            if worst_plant is None or excess > worst_plant:
                worst_plant = excess
        else:
            if worst_geo is None or val > worst_geo:
                worst_geo = val
    check(tag + ' dual certificate feasible over all 2817 library spectra',
          worst_geo <= TOL and worst_plant <= TOL,
          f'exact worst geo excess={float(worst_geo):.3e}, worst plant excess={float(worst_plant):.3e}')
    # minimum == plant fraction == claimed fraction
    minimum = offset + sum(wi * mi for wi, mi in zip(w, measured)) - EPS * sum(abs(x) for x in w)
    plant_frac = sum(v for k, v in recipe.items() if k in plants)
    d1 = abs(minimum - plant_frac)
    d2 = abs(minimum - proof['fraction'])
    check(tag + ' dual minimum == recipe plant fraction == claimed fraction',
          d1 <= TOL and d2 <= TOL,
          f'minimum={float(minimum):.12f} plant_frac={float(plant_frac):.12f} '
          f'devs {float(d1):.2e}/{float(d2):.2e}')
    # grain.csv cross-check
    added = '' if len(w) == 4 else '450+480'
    row = next(r for r in table('grain.csv')
               if r['instrument'] == name and r['library'] == 'no TS-10A' and r['added_nm'] == added)
    d3 = abs(minimum - F(row['minimum_plant_at_005']))
    check(tag + ' matches grain.csv minimum_plant_at_005', d3 <= TOL,
          f'exact dev {float(d3):.3e}')
    headline.append(proof['fraction'])

rounded = [round(100 * float(f), 2) for f in headline]
check('B5 headline minima round to [3.22, 27.17, 3.17, 23.17]',
      rounded == [3.22, 27.17, 3.17, 23.17], f'got {rounded}')
# geology-only fit permitted when other instrument coarse sample restored
gonly = [r for r in table('grain.csv')
         if r['library'].startswith('other coarse') and r['added_nm'] == '450+480']
check('B6 geology-only fit < eps when other coarse sample restored',
      len(gonly) == 2 and all(F(r['geology_only']) < EPS and F(r['minimum_plant_at_005']) == 0
                              for r in gonly),
      f'rows={[(r["instrument"], r["geology_only"]) for r in gonly]}')

# ---- C. audit.json mixtures + linear upper bounds ----
audit = load_json('audit.json')
check('C0 26 audit trials', len(audit) == 26, f'got {len(audit)}')
worst_recon = F(0)
worst_bound = F(0)
for name, trial in audit.items():
    lib = [k for k in geo if k.startswith('UM')] if name.startswith('original_') else geo
    w = trial['weights']
    channels = trial['channels']
    f = trial['maple']
    left = mix_exact(trial['left'])
    lsum = sum(trial['left'].values(), F(0))
    rsum = sum(trial['right'].values(), F(0))
    # check.py mixes left with amount=1 and right with amount=1-f:
    right = [F(0)] * len(grid)
    for key, wv in trial['right'].items():
        row = spectra[key]
        for i in range(len(grid)):
            right[i] += row[i] * wv
    right = [x + f * y for x, y in zip(right, spectra[MAPLE])]
    d_left = maxdiff(left, trial['fake'])
    d_right = maxdiff(right, trial['true'])
    worst_recon = max(worst_recon, d_left, d_right)
    sums_ok = abs(lsum - 1) <= TOL and abs(rsum - (1 - f)) <= TOL
    d_chan = maxdiff(sel(left, channels), sel(right, channels))
    scores = [sum(wi * si for wi, si in zip(w, sel(spectra[k], channels))) for k in lib]
    low, high = min(scores), max(scores)
    plant = sum(wi * si for wi, si in zip(w, sel(spectra[MAPLE], channels)))
    upper = (high - low + EPS * sum(abs(x) for x in w)) / (plant - low)
    worst_bound = max(worst_bound, abs(f - upper), abs(f - trial['bound']))
    ok = (d_left <= TOL and d_right <= TOL and d_chan <= EPS + TOL and sums_ok
          and plant > low and abs(f - upper) <= F(1, 10**6) and abs(f - trial['bound']) <= TOL)
    if not ok:
        check(f'C trial {name}', False,
              f'recon L={float(d_left):.2e} R={float(d_right):.2e} chan={float(d_chan):.2e} '
              f'bound dev={float(abs(f - upper)):.2e}')
check('C1 all 26 mixtures reconstruct stored fake/true within float noise',
      worst_recon <= TOL, f'exact worst reconstruction dev = {float(worst_recon):.3e}')
check('C2 all 26 linear upper bounds match stored maple fractions',
      worst_bound <= F(1, 10**6), f'exact worst bound dev = {float(worst_bound):.3e}')
f4 = [audit['extended_' + k]['maple'] for k in ('anchors', '690', '720', 'pair')]
check('C3 headline max maple mimicry rounds to [95.9, 95.9, 74.3, 43.4]',
      [round(100 * float(x), 1) for x in f4] == [95.9, 95.9, 74.3, 43.4],
      f'got {[round(100 * float(x), 1) for x in f4]} '
      f'(exact pair bound = {float(f4[3]):.10f})')

# ---- D. per-item CSV metrics ----
pairs = table('pairs.csv')
best = min(pairs, key=lambda r: F(r['hidden']))
check('D1 pairs.csv has 1178 rows and argmin hidden pair is (690,720)',
      len(pairs) == 1178 and (best['nm1'], best['nm2']) == ('690', '720'),
      f'n={len(pairs)} best=({best["nm1"]},{best["nm2"]}) hidden={best["hidden"]}')
outcomes = table('heldout_pairs.csv')
sums = [sum(int(r[k]) for r in outcomes) for k in ('fixed', 'adaptive')]
check('D2 heldout_pairs.csv 4436 rows, fixed/adaptive sums == 1743/1767',
      len(outcomes) == 4436 and sums == [1743, 1767], f'n={len(outcomes)} sums={sums}')
tvals = sorted(F(r['pair']) for r in table('transfer.csv'))
n = len(tvals)
median = tvals[n // 2] if n % 2 else (tvals[n // 2 - 1] + tvals[n // 2]) / 2
check('D3 transfer.csv median(pair) == 0.507847 (exact)',
      abs(median - F('0.507847')) <= F(1, 10**6),
      f'n={n} exact median={float(median):.12f} dev={float(abs(median - F("0.507847"))):.3e}')

# ---- E. triple-witness certificate ----
wit = load_json('triple_witnesses.json')
base = [670, 850, 700, 730]
valid = [nm for nm in grid if all(abs(nm - b) >= 20 for b in base)]
triples = {t for t in combinations(valid, 3) if t[1] - t[0] >= 20 and t[2] - t[1] >= 20}
check('E1 admissible wavelength triples == 11560', len(triples) == 11560, f'got {len(triples)}')
lib2 = limited + plants
all_hit_base = True
for which, indices, weights, _ in wit['fits']:
    cand = [F(0)] * len(grid)
    for i, wv in zip(indices, weights):
        row = spectra[lib2[i]]
        for j in range(len(grid)):
            cand[j] += row[j] * wv
    tgt = spectra[coarse[which]]
    hits = {nm for nm, x, y in zip(grid, cand, tgt) if abs(x - y) <= EPS}
    if not set(base) <= hits:
        all_hit_base = False
        print('   fit fails to hit base bands:', which, sorted(set(base) - hits))
    triples = {t for t in triples if not hits.issuperset(t)}
check('E2 every witness fit matches the coarse sodalite at all 4 base bands', all_hit_base)
remaining = sorted(triples)
check('E3 surviving triples == {(450,480,770),(450,480,780),(450,480,790)}',
      remaining == [(450, 480, 770), (450, 480, 780), (450, 480, 790)], f'got {remaining}')
check('E4 matches witnesses["both_excluded"]',
      sorted(map(tuple, wit['both_excluded'])) == remaining)

print()
if FAILS:
    print(f'RESULT: FAIL ({len(FAILS)} failed checks: {FAILS})')
    sys.exit(1)
print('RESULT: ALL CHECKS PASS (exact Fraction arithmetic, independent implementation)')
sys.exit(0)
