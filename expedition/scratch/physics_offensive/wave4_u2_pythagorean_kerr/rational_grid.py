"""Check the two separately written routines on bounded rational labels."""
import json, os, runpy
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
from collections import Counter

base = Path(os.environ["F"])
predict = runpy.run_path(str(base/"verify.py"))["classify"]
cube = runpy.run_path(str(base/"crosscheck.py"))["evaluate"]
seen = set()
counts = Counter()
for n in sorted({F(a,b) for a in range(1,16) for b in range(1,11)}):
    for trace in range(-36,37):
        for e in (-1,1):
            d = trace*trace - 4*e
            if d<=0 or isqrt(d)**2==d:
                continue
            for side in (-1,1):
                (a,b),branch=cube(n,trace,e,side)
                if b>=0 or a<=0:
                    continue
                N=(a*a-b*b*d)/64
                if N<=0:
                    continue
                C=F(isqrt(N.numerator),isqrt(N.denominator))
                if C*C != N:
                    continue
                chi=8*C/a
                m=C/n**2
                answer=predict(n,m,chi)
                if [trace,e,side,branch] not in answer[0] or answer[1] is not None:
                    raise AssertionError((n,m,chi,trace,e,branch,answer))
                seen.add((n,m,chi,trace,e,side,branch))
                counts[f"{e} {branch}"]+=1
print(json.dumps(dict(irrational_t_verified=len(seen),by_norm_branch=counts,rows=[[str(n),str(m),str(chi),k,e,s,b] for n,m,chi,k,e,s,b in sorted(seen)]),indent=2))
