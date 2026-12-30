import importlib.util, sys
from fractions import Fraction as F
from itertools import combinations
P="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_u5_sphere_packing/verify_cloud_u5.py"
spec=importlib.util.spec_from_file_location("u5",P); u5=importlib.util.module_from_spec(spec); spec.loader.exec_module(u5)
B=u5.blocks()
for d,n in [(22,79),(23,88),(23,102)]:
    X,c=u5.build(d,n,B)
    Y=[u5.rational(d,x) for x in X]
    mx=max(abs(v) for (vec,r) in Y for v in vec+(r,))
    ceil=u5.ceiling(c)
    v=u5.qmax(d,n,Y)
    slack=F(ceil,10**12)-c
    print(d,n,"digits",len(str(mx)),"ceil",ceil,"slack(ceil/1e12 - c) =",float(slack), "qmax-c",float(v-c))
    Xm=max(abs(t) for x in X for t in x); print("   algebraic X digits",len(str(Xm)))
