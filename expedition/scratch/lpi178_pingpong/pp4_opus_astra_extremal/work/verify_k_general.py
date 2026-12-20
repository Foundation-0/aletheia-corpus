"""Exact verifier: seeds (window of P=4k-2 consecutive n) + Paley block (p=2k-1 prime) => cost==law==LB.
usage: python3 verify_k_general.py k seeds.json [n0]   (seeds: {"n":{"cols":[hexstring,...]}})"""
import sys, json, itertools
sys.path.insert(0, __file__.rsplit('/',1)[0])
from math import comb
from verify_m10_lib import law, lower_bound, codegrees
from paley_block import block
k=int(sys.argv[1]); P=4*k-2; p=2*k-1
raw=json.load(open(sys.argv[2]))
seeds={int(n):[tuple(int(ch,16) for ch in c) for c in v["cols"]] for n,v in raw.items()}
blk=[tuple(sorted(c)) for c in block(p)]
n0=int(sys.argv[3]) if len(sys.argv)>3 else min(n for n in seeds if all(m in seeds for m in range(n,n+P)))
win=range(n0,n0+P)
missing=[n for n in win if n not in seeds]
if missing: print("FAIL missing seeds",missing); sys.exit(1)
checked=0
for n in range(n0,n0+6*P):
    m,rr=divmod(n-n0,P); cols=seeds[n0+rr]+blk*m
    if len(cols)!=n or any(len(c)!=k for c in cols): print("FAIL shape",n); sys.exit(1)
    v=codegrees(k,cols)
    for t in range(2,9):
        a=sum(comb(x,t) for x in v); L=law(k,n,t); B=lower_bound(k,n,t)
        if not a==L==B: print("FAIL",n,t,a,L,B); sys.exit(1)
        checked+=1
extra=sorted(n for n in seeds if n<n0 and all(sum(comb(x,t) for x in codegrees(k,seeds[n]))==law(k,n,t) for t in range(2,6)))
print(f"OK k={k} ({2*k} rows): window n0={n0}, P={P}; {checked} (n,t) exact cost==law==LB; extra exact small n: {extra}")
