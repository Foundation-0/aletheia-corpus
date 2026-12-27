import sys,time
sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v6_universal_cert_metatheory/deliverable')
import universal_cert_compiler as U
from fractions import Fraction as F
sel=sys.argv[1]
spec=U.Spec(U.load_json(open(f'{sys.path[0]}/specs/domain_{sel}.json').read()))
task=spec.raw['tasks']['cliff']; loop=U.ClosedLoop(spec,task['law'])
slot=[p['name'] for p in spec.params].index(task['parameter'])
a,b=[F(x) for x in task['range']]
def box(l,h): return [(l,h) if j==slot else (v,v) for j,v in enumerate(spec.nominal)]
g=lambda v:float(F(v,1<<40))
def go(l,h,goal,bits):
    t=time.time(); B=(U.EitherBuilder if goal=='either' else U.TubeBuilder)(loop,box(l,h),goal,bits)
    try: B.run(); r='OK '+B.goal
    except Exception as e: r=type(e).__name__+' '+str(e)
    s=B.steps[-1] if B.steps else None
    print(f'{float(l):.5f} {float(h):.5f} {goal} {bits} {r} steps={len(B.steps)} t={float(sum(x.ticks for x in B.steps)*spec.horizon/U.TICKS):.3f} dt={time.time()-t:.2f}', [round(g(sum(p)),4) for p in s.lo] if s else '',[round(g(sum(p)),4) for p in s.hi] if s else '',s and s.status, 'minstep',min(x.ticks for x in B.steps) if B.steps else '',flush=True)
for i in range(0,9): go(a+(b-a)*i/8,a+(b-a)*i/8,'either',20)
if len(sys.argv)>2:
    for l,h,goal in eval(sys.argv[2]): go(F(l),F(h),goal,int(sys.argv[3]) if len(sys.argv)>3 else 18)
