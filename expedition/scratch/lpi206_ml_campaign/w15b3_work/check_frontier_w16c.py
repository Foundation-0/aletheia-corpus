import json
from fractions import Fraction
from pathlib import Path

path=Path('scratch/lpi206_ml_campaign/w15b3_work/w16c_normal.json')
d=json.loads(path.read_text())
viable=[r for r in d['schemes'] if r['rationality']!='non_dyadic' and Fraction(r['max_abs_coeff'])<=4 and r['addition_ratio'] is not None]
vectors={r['file']:(Fraction(r['schoolbook_products']-r['rank'],r['schoolbook_products']),Fraction(r['G_per_mnp']),Fraction(r['addition_ratio'])) for r in viable}
nondominated=set()
for name,(cut,g,a) in vectors.items():
    if not any(c>=cut and h<=g and b<=a and (c>cut or h<g or b<a) for c,h,b in vectors.values()):
        nondominated.add(name)
if nondominated!=set(d['frontier']): raise RuntimeError('frontier mismatch')
print('eligible',len(viable),'nondominated',len(nondominated),'matches')
