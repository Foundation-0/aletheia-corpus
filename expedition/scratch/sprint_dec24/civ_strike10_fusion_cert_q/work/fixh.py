import sys;sys.path.insert(0,'../deliverable');sys.dont_write_bytecode=True
from fractions import Fraction as Q
import fusion_cert_engine as E, check_fusion_certificate as C
pl=[(g,t,Q(1)) for g in E.GROWTH_BOX for t in E.WALL_BOX]
import itertools
base=[Q("57.807"),Q("32.333"),Q("20.26")]
for k in range(0,20):
    for dg in (2,3):
        H=[Q(round(b*(1-Q(k,10**4))*10**dg),10**dg) for b in base]
        try:
            C.check_invariant(E.OUTER["shape"],E.RECOVERY_GAIN,H,pl,Q(1),Q(1,100),E.PUSH,E.LIMIT,E.GAP);print(k,dg,[str(h) for h in H]);
        except C.MathReject as e: pass
