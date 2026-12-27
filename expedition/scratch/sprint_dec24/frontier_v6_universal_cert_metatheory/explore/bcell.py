import sys,time
sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v6_universal_cert_metatheory/deliverable')
import universal_cert_compiler as U
from fractions import Fraction as F
spec=U.Spec(U.load_json(open(f'{sys.path[0]}/specs/domain_b.json').read()))
L={n:U.ClosedLoop(spec,n) for n in spec.raw['laws']}
g=lambda v:round(v/(1<<40),4)
for law in sys.argv[1].split(','):
  for box in ([(F(1,2),F(1,2)),(F(1),F(1))],[(F(1,2),F(101,200)),(F(1),F(1))],[(F(1,2),F(1,2)),(F(1),F(101,100))],[(F(1,2),F(101,200)),(F(1),F(201,200))],[(F(105,200),F(106,200)),(F(98,100),F(197,200))],[(F(47,100),F(95,200)),(F(203,200),F(102,100))]):
    t=time.time(); b=U.TubeBuilder(L[law],box,'safe',12)
    try: b.run(); r='OK'
    except Exception as e: r=str(e)
    s=b.steps[-1]
    print(law,[[float(x) for x in q] for q in box],r,len(b.steps),'t',round(sum(q.ticks for q in b.steps)*12/U.TICKS,2),[g(sum(p)) for p in s.lo],[g(sum(p)) for p in s.hi],s.status,s.pattern if box[0][0]!=box[0][1] else '',round(time.time()-t,2),flush=True)
