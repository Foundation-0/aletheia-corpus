import sys; sys.dont_write_bytecode=True; sys.path.insert(0,'../deliverable')
from bench import *
from collections import Counter
nl=load('proof_tile'); b=Bench('../work/sim',nl)
o=b.run(["B 2 2 4 1 0 0 1","J 3 1000 100","R 1 2 0","N"])
print(o[0]); c=list(map(int,o[1].split()))
drv={b.ids[x]:cl for cl in nl['cells'] for x in cl[3]}
tot=Counter(); 
for n,k in enumerate(c):
    if n in drv: tot[drv[n][1].split('.')[1] if '.' in drv[n][1] else drv[n][1]]+=k
print(tot.most_common(12)); print([(k,drv[n][:2]) for k,n in sorted(((k,n) for n,k in enumerate(c) if n in drv),reverse=True)[:8]])
o=b.run(["B 2 2 4 1 0 0 1","U","R 1 2 0","N"]); print(o[0]); c=list(map(int,o[1].split())); print(sum(c), max(c))
