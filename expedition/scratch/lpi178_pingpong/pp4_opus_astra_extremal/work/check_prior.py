import sys; sys.path.insert(0,'work')
from math import comb as C
from verify_m10_lib import law, lower_bound
bad=0
for n in range(6,400):
    q,r=divmod(n,5)
    for t in range(2,9):
        six=30*C(q,t)+6*r*C(q,t-1)+(4*C(q-1,t-2) if n%10==5 else 0)
        if six!=law(3,n,t) or six!=lower_bound(3,n,t): bad+=1; print("6row",n,t,six,law(3,n,t),lower_bound(3,n,t))
for n in range(8,400):
    q,r=divmod(3*n,14)
    for t in range(2,9):
        e=56*C(q,t)+4*r*C(q,t-1)+(4*C(q-1,t-2) if n%14==5 else 0)+(4*C(q,t-2) if n%14==9 else 0)
        if e!=law(4,n,t) or e!=lower_bound(4,n,t): bad+=1; print("8row",n,t,e,law(4,n,t))
print("prior 6-row & 8-row theorems reproduced by universal law:", "OK" if bad==0 else f"{bad} mismatches")
