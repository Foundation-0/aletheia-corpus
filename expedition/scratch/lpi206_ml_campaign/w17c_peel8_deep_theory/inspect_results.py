"""Human-readable tabulation of the canonical audit JSON."""
from fractions import Fraction as Q
import json
from pathlib import Path
def f(a):
    return round(float(Q(a)),7)
def row(*args):
    print(*(f(x) for x in args))
d=json.loads(Path(__file__).with_name('analysis.json').read_text())
bi=d['B_vs_I']
for k,m in d['exact_source']['models'].items():
 a=d['derived'][k];c=a['controls'];s=m['traces']
 print(k,'energy', f(m['energy_parallel']),[f(q) for q in a['pooled_norm_equivalents'].values()])
 print('prior',*[q for p,q in a['W14'].items() if 'only' not in p]);print('last',c['last_affine_segment_ideal_bounds'])
 for t in d['stage_order']:
  r=s[t];print(t, end=' ')
  row(*(r['lens_word'][p] for p in ('clean','par_delta','perp_delta','full_delta','interaction')),r['raw_word_projection']['interaction'],r['lens_digit']['interaction'],a['trajectory'][t].get('lens_over_raw_contrast',{}).get('interaction',1))
 for t,spec in a['svd'].items():
  print(t,spec['modes_for_percent']['90'],spec['ranks']['1e-2'], end=' ');row(spec['frobenius'],spec['effective_rank'],spec['shares']['1'],spec['shares']['3'],bi['spectrum'][t]['cosine'],bi['spectrum'][t]['difference_norm'])
 for t,r in a['suffix_FD'].items():
  if t.startswith('0'):
   print(t,end=' ');row(*[u for p in ['par','perp'] for u in m['jvp'][t][p].values()], *r['perp_over_par'].values(), r['par']['post_over_raw'], r['perp']['post_over_raw'])
  if '26' in t:print(t,[(p,f(u)) for p,u in r.items()])
 for j in ['24','25','26','27','all']:
  q=c['branch_factorials'][j]['full']
  print('factorial',j,len(q['opposite_diagonal_equal_ID_conflicts']),end=' ')
  row(*(q[a][p] for a in ('margin_word','interaction_word') for p in ('gate_given_clean_value','gate_given_live_value','value_given_clean_gate','value_given_live_gate','mixed','gate_avg','value_avg')))
  for part in ('attn','mlp','gate','value'):
   key=f'freeze_{part}_{j}_full';z=m['controls'][key]
   print(part,j,z['word_sub'],end=' ');row(z['margin_word'],z['interaction_word'],c['by_control'][key]['word']['attenuation'])
 for t,r in c['selected_pairs'].items():print(t,r['kept'],r['gained'],r['lost'])
 for part in ('clean','par','perp','full','par_energy_matched','perp_energy_matched','cross_par_gate_full','cross_perp_gate_full'):
  o=c['by_control'][part];z=m['controls'][part]
  print(part,o['distinct_owners'],z['word_sub'],z['orig_add'],z['other'],o['vs_full']['kept'],end=' ');row(z['margin_word'],z['margin_digit'])
for t,r in bi['trajectory_cosines'].items():print(t,end=' ');row(r['cosine'],r['difference_norm'],r['norm_ratio_I_B'],r['difference_over_B'])
for t,r in bi['stage_change'].items():print(t,end=' ');row(*r['lens_word']['interaction'].values())
for p in ('full','par_energy_matched','freeze_value_27_full','cross_par_gate_full'):print(p,bi['wins_B_to_I'][p]['kept'])
print('W14 cos',bi['W14_per_swap_interactions']['cosine']);row(d['W14C_whitening']['median_of_ratios'],d['W14C_whitening']['ratio_of_medians'])
