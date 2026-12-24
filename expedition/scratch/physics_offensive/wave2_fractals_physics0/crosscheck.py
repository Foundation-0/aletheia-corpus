"""Independent checks of selected certificate outputs, no imports from studies."""
from collections import Counter
from fractions import Fraction as Q
import json
import os
from pathlib import Path
from math import gcd

C=Path(os.environ["C"])
F=json.loads((C/'fractals'/os.environ['F']/'CERT.json').read_text())
P=json.loads((C/'physics0'/os.environ['P']/'CERT.json').read_text())
count=0

def check(ok):
    global count
    if not ok:
        raise ValueError("crosscheck failed at "+str(count))
    count+=1

# Scale alpha, instead of y, by the denominator b of the horizon
# coefficient. Every rational root gives an integer beta=b*alpha.
# All roots lie inside |alpha|<=2*n+m by direct domination of the cubic.
census=Counter()
for a,b in [(1,3),(1,2),(2,3),(1,1)]:
    for n in range(1,11):
        for m in range(1,17):
            lim=b*(2*n+m)
            hits=sum(z**3-2*(b*n)**2*z+(b*n)**2*m*a==0 for z in range(-lim,lim+1))
            # Test existence by exact sign at the stationary point.
            positives=2*int((3*m*a)**2*3 < 2*(4*n*b)**2)
            census[f"{positives} positive, {hits} rational"]+=1
check(census==F["grid"])
print("integer scaling census",dict(census))

# Recover odd-index Pell numbers from the original two-term recurrence.
p,q=0,1
for i in range(1,18):
    p,q=q,p+2*q
    if i>=3 and i%2:
        r=P["pell"][(i-3)//2]
        check(r["D"]==p and r["L"]==q-p)
        check(Q(r["gap"])==8-Q(2*(q-p),p)**2)
print("Pell recurrence through index 17 verified")

# Moment equations for a monic Gaussian node polynomial. No Rodrigues
# expansion or node arithmetic. For full range use t=x^2 as independent variable.
def solve(A,b):
    a=[r+[x] for r,x in zip(A,b)]
    for j in range(len(b)):
        a[j]=[x/a[j][j] for x in a[j]]
        for i in range(len(b)):
            if i!=j:
                a[i]=[x-y*a[i][j] for x,y in zip(a[i],a[j])]
    return [row[-1] for row in a]

for label,step in [('full',2),('shifted',1)]:
    for n in range(1,5):
        row=P['quadrature'][label][f'S{2*n}']
        u=[Q(1,step*j+1) for j in range(2*n)]
        poly=solve([u[i:i+n] for i in range(n)],[-x for x in u[n:]])
        seq=u[:n]
        while len(seq) <= 4*n:
            seq.append(-sum(a*b for a,b in zip(poly,seq[-n:])))
        check(seq[:2*n]==u)
        check(Q(row['continuum_minus_rule'])==Q(1,step*2*n+1)-seq[2*n])
        moments=seq[::2//step]
        D=solve([moments[i:i+n] for i in range(n)],[-x for x in moments[n:2*n]])+[1]
        check(D==list(map(Q,row['D'])))
        B=list(map(Q,row['B']))
        for j in range(n):
            check(B[j]==sum(x*y for x,y in zip(D[j+1:],moments)))
        check(Q(row['a1_squared_conservative'])==4*moments[1])
        print(label,2*n,"ok")
print("CROSSCHECK_OK",count)
