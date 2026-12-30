import sys, json, math,itertools
sys.path.insert(0,sys.argv[1])
import verify_door21_killing_cartan_collapse as v
n=int(sys.argv[2])
if n in [2,4]:
 t = "G" if n==2 else "F"
 R=v.positive(v.cartan(t,n))
 A={(0,)*n:1}
 from collections import Counter
 for row in R:
    out=Counter()
    for a,c in A.items():
        for i,x in enumerate(row):
            if x: out[a[:i]+(a[i]+1,)+a[i+1:]]+=x*c
    A=out
else: A=v.calc(n)
json.dump(list(A.items()),open(f'.work/{n}.json','w'))
