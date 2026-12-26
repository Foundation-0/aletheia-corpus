import json,math
from scipy.stats import ttest_rel
r=json.load(open("STAGE1_VERDICT.json"))
n=0
for k,g in r["groups"].items():
 d,c=k.split("_",1)
 fits={(v['seed'],v['arm']):v for v in r['runs'] if v['width']==int(d) and v['corpus']==c}
 def costs(a):
  vals=[]
  for seed in (17,29,43,71,101):
   rec=fits[seed,a]
   size,extra=(376726,96) if c=='cpython' else (211538,64)
   vals.append((rec['main_nats']/math.log(2)+rec['fiber_nats']/math.log(2)+extra)/size)
  return vals
 full=costs('MTF_Tier_Inline_L2')
 for arm,s in g['savings'].items():
  v=costs(arm)
  p=ttest_rel(v,full).pvalue
  if not math.isclose(p,s['p'],rel_tol=1e-8,abs_tol=1e-16): raise ValueError((p,s['p']))
  if any(abs(x-y-z)>1e-12 for x,y,z in zip(v,full,s['gains'])):raise ValueError(k)
  n+=1
print(n,'independent paired tests verified')
