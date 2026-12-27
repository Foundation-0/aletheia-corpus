import json,sys
from jobs import *
S4={'S_um':400.}
D=dict(main=[],ablation=[],area_pareto=[],S_sweep=[],fouling=[])
for n,l in (('ro','SWRO + MVR'),('cas3','cascade'),('bat','batch mvr'),('hyb','hybrid')):
    b=best(n,None,S4); b=best(n,14.,S4) or b
    D['main'].append(dict(label=l,arch=b['arch'],phys=b['ph'],design=b['design']))
json.dump(D,open('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v7_desalination_zld/deliverable/architectures.json','w'))
