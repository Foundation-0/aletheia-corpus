import sys,time,json
sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v6_universal_cert_metatheory/deliverable')
import universal_cert_compiler as U
from fractions import Fraction as F
for d,law,pt in (('a','feedforward_feedback',None),('b','raised_voltage',None),('c','level_feedback',None)):
    spec=U.Spec(U.load_json(open(f'{sys.path[0]}/specs/domain_{d}.json').read()))
    loop=U.ClosedLoop(spec,law)
    t=time.time()
    try:
        b=U.TubeBuilder(loop,[(v,v) for v in spec.nominal],'safe',20).run()
        print(d,law,len(b.steps),[float(x) for x in b.objective()],time.time()-t, [s.ticks for s in b.steps][:60])
        print([float(F(v,1<<40)) for v in b.finish[1]],[float(F(v,1<<40)) for v in b.finish[2]])
    except U.TubeFailure as e: print(d,law,'FAIL',e,time.time()-t)
