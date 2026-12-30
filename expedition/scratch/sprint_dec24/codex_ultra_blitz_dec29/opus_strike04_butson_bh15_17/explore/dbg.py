import subprocess, itertools, cmath
from fractions import Fraction
from run_lp2 import classes, phi_table
from cms_lp import zfamily, ramanujan, units
n,q=5,12
cl=classes(n,q); zs=zfamily(n,q,3)[:15]
ex=phi_table(n,q,cl,zs)
inp=[f"{n} {q}",str(len(cl))]+[" ".join(map(str,c)) for c in cl]+[str(len(zs))]+[" ".join(map(str,z)) for z in zs]
fl=subprocess.run(["./sep","tab"],input="\n".join(inp)+"\n",capture_output=True,text=True).stdout.split("\n")
# brute force
def brute(c,d):
    X=[a for a in range(q) for _ in range(c[a])]; Z=[b for b in range(q) for _ in range(d[b])]
    tot=0;cnt=0
    for p in itertools.permutations(X):
        for r in units(q):
            tot+=cmath.exp(2j*cmath.pi*r*sum(x*z for x,z in zip(p,Z))/q).real; cnt+=1
    return tot/cnt
for z,e,f in zip(zs,ex,fl):
    print(z,[float(x) for x in e],f,[round(brute(c,z),6) for c in cl])
