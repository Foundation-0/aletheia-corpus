import json,statistics as st
from fractions import Fraction as F
s=json.load(open('deliverable/results.json'))
print(s['config'])
for t,d in s['records'].items():
 for f in ('1','2','4','6'):
  print(t, f,*(f"{st.mean(row[m][f]['accuracy'] for row in d)*100:.1f}" for m in s['config']['models']))
for r in s['comparisons']:
 if float(F(r['p_holm']))<.05 and ('Loxo' in r['a']+r['b']):
  print(r['task'],r['factor'],r['a'],r['b'],float(F(r['mean_diff']))*100,r['wins'],r['losses'],float(F(r['p_holm'])))
