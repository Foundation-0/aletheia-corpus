import json
import sys
from fractions import Fraction
from pathlib import Path
p=Path(sys.argv[1] if len(sys.argv)>1 else 'scratch/lpi206_ml_campaign/w15b3_work/w16c_normal.json')
d=json.loads(p.read_text())
rows=d['schemes']
byfile={r['file']:r for r in rows}
front=sorted((byfile[x] for x in d['frontier']),key=lambda r:(-Fraction(r['schoolbook_products']-r['rank'],r['schoolbook_products']),Fraction(r['G_per_mnp']),Fraction(r['addition_ratio']),r['file']))
print('counts',d['counts'],'classes',d['rationality_counts'],'frontier size',len(front),'controls',len(d.get('corrupted_rejected_by_both',[])),'reference',len(d['reference_selected']))
print('minimum ratio',min(Fraction(r['G_per_mnp']) for r in rows))
print('minimum schemes',sum(Fraction(r['G_per_mnp'])==min(Fraction(x['G_per_mnp']) for x in rows) for r in rows))
print('TOP OMEGA')
for r in sorted(rows,key=lambda r:(r['omega_eff'],r['file']))[:10]: print(r['file'],r['shape'],r['rank'],r['omega_eff'])
print('FRONTIER')
for r in front: print(r['file'],r['shape'],r['rank'],str(Fraction(r['schoolbook_products']-r['rank'],r['schoolbook_products'])),r['G_per_mnp'],r['addition_ratio'],r['max_abs_coeff'],r['rationality'])
