import sys,time,cProfile,pstats
sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v6_universal_cert_metatheory/deliverable')
import universal_cert_compiler as U
from fractions import Fraction as F
spec=U.Spec(U.load_json(open(f'{sys.path[0]}/specs/domain_{sys.argv[1]}.json').read()))
loop=U.ClosedLoop(spec,sys.argv[2])
b=U.TubeBuilder(loop,[(v,v) for v in spec.nominal],'safe',12)
pr=cProfile.Profile();pr.enable()
try: b.run()
except Exception as e: print(repr(e))
pr.disable(); print(len(b.steps)); pstats.Stats(pr).sort_stats('tottime').print_stats(12)
