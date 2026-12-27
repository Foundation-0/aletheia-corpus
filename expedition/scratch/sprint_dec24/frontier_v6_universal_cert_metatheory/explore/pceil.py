import sys,time,cProfile,pstats
sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v6_universal_cert_metatheory/deliverable')
import universal_cert_compiler as U
from fractions import Fraction as F
spec=U.Spec(U.load_json(open(f'{sys.path[0]}/specs/domain_{sys.argv[1]}.json').read()))
box=[(v,v) for v in spec.nominal] if sys.argv[2]=='n' else spec.box
o=U.DualProblem.supremum; log=[]
def sup(self,bound,tail,tol):
    n=[0]; c=bound.__class__.__call__
    t=time.time(); r=o(self,bound,tail,tol); log.append((round(time.time()-t,2),round(r/U.ONE,4))); return r
U.DualProblem.supremum=sup
pr=cProfile.Profile();pr.enable(); t=time.time()
r=U.compile_ceiling(spec,box)
pr.disable(); print(float(F(r['value'])),'samples',len(U.DualProblem(spec,box).samples),log); pstats.Stats(pr).sort_stats('cumtime').print_stats(14)
