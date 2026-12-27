import sys,time
sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v6_universal_cert_metatheory/deliverable')
import universal_cert_compiler as U
from fractions import Fraction as F
spec=U.Spec(U.load_json(open(f'{sys.path[0]}/specs/domain_{sys.argv[1]}.json').read()))
box=[(v,v) for v in spec.nominal]
o=U.propose_multipliers
def pm(*a):
    t=time.time(); r=o(*a); print('lp',round(time.time()-t,2),[[float(x) for x in l] for l in r[0]][:3],r[1][:2],flush=True); return r
U.propose_multipliers=pm
os_=U.MultiplierSearch.settle; oe=U.MultiplierSearch.enter; cnt=[0,0]
def st(self,pool):
    t=time.time(); 
    try: return os_(self,pool)
    finally: cnt[1]+=1; print('settle',cnt[1],'pool',len(pool),'pivots',cnt[0],round(time.time()-t,2),flush=True)
def en(self,row): cnt[0]+=1; return oe(self,row)
U.MultiplierSearch.settle=st; U.MultiplierSearch.enter=en
oc=U.SlopeBound.__call__; n=[0]
def call(self,lo,hi):
    n[0]+=1; r=oc(self,lo,hi)
    if n[0]%2000==0: print('box',n[0],[float(F(x,U.ONE)) for x in r[:2]],r[2],[(round(a/U.ONE,4),round(b/U.ONE,4)) for a,b in zip(lo,hi)][:self.inputs],flush=True)
    return r
U.SlopeBound.__call__=call
t=time.time(); r=U.compile_ceiling(spec,box); print(float(F(r['value'])),n,time.time()-t)
