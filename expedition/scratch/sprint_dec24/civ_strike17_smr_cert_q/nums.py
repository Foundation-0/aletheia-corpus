import sys,json; sys.path.insert(0,'deliverable')
from smr_engine import *
B={k:json.load(open(f'deliverable/certs/cert{k}.json'))['body'] for k in (1,2,3,4)}
fl=lambda s:round(float(Fraction(s)),4)
b=B[1]
for k in ('linear',): print(b[k]['m_const'],b[k]['UA_const'],b[k]['pool_left_kg'],b[k]['tube']['claims'],[fl(x) for x in b[k]['tube']['claims'].values()])
print(b['exact_safe']['t_safe'],b['exact_violation']['t_violation'],b['ablation_const_flow']['t_violation'],b['flow_at_t_safe'],b['wet_at_t_safe'],fl(b['flow_at_t_safe'][1]))
print('no-uncover',b['ablation_no_uncover']['claims']['Thot_max'])
print('tube width',max(fl(Fraction(u-l,NODE)) for u,l in zip(b['exact_safe']['upper'],b['exact_safe']['lower'])))
for c in B[2]['cliffs']: print(c['name'],c['safe_value'],c['bad_value'],c['relative_width'],c['bad']['t_violation'],c['bad']['trips'])
b=B[3]; print(b['min_gain'],b['uniform_gain'],b['min_upgrade_t'],b['max_baseline_t'])
for k in ('Thot_max','Tclad_max','HF_max'): m=max((Fraction(c['upgrade']['claims'][k]) for c in b['cells'])); print(k,m,fl(m))
print('gain max',fl(max(Fraction(c['gain']) for c in b['cells'])))
b=B[4]; print({k:b[k] for k in ('ceiling','efficiency','energy_efficiency','ua_floor','ua_floor_time','min_cell_efficiency','pool_capacity_kJ')},b['upgrade']['t_safe'])
# prompt-form ceiling without primary storage
p=num(UPGRADE); lo,hi=0,10**6
while hi-lo>1:
    m=(lo+hi)//2
    if p['P0']*DK.at(m)[2]>306120000: hi=m
    else: lo=m
print('ceiling without storage',hi,hi/3600)
