import json
from fractions import Fraction as F
B={k:json.load(open(f'deliverable/certs/cert{k}.json'))['body'] for k in (1,2,3,4)}
fl=lambda s:round(float(F(s)),4)
c=B[1]
def sh(n,b): print(n,b['kind'],b['steps'],round(b.get('t_safe',b.get('t_violation'))/3600,3),b.get('trips'),{k:fl(v) for k,v in b.get('claims',{}).items()})
print('lin',fl(c['linear']['m_const']),fl(c['linear']['UA_const']),c['linear']['pool_left_kg']); sh('lin',c['linear']['tube'])
for k in ('exact_safe','exact_violation','ablation_no_uncover','ablation_const_flow'): sh(k,c[k])
print([fl(x) for x in c['flow_at_t_safe']],[fl(x) for x in c['wet_at_t_safe']])
for x in B[2]['cliffs']: print(x['name'],x['safe_value'],x['bad_value'],'1/',round(1/float(F(x['relative_width'])),1)); sh('',x['safe']); sh('',x['bad'])
c=B[3]; print('gain',c['min_gain'],fl(c['min_gain']),c['uniform_gain'],fl(c['uniform_gain']),c['min_upgrade_t']/3600,c['max_baseline_t']/3600)
for x in c['cells'][::9]: print(x['index']); sh('u',x['upgrade']); sh('b',x['baseline'])
print({k:(max if k!='wet_min' else min)(fl(x['upgrade']['claims'][k]) for x in c['cells']) for k in ('Thot_max','Tclad_max','HF_max','wet_min')})
c=B[4]; sh('u',c['upgrade']); print({k:(c[k],fl(c[k])) for k in ('ceiling','efficiency','energy_efficiency','ua_floor','ua_floor_time','min_cell_efficiency','pool_capacity_kJ')},c['ceiling']/3600)
