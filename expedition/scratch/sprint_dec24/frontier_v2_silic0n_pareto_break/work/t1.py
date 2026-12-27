import sys; sys.dont_write_bytecode=True; sys.path.insert(0,'../deliverable')
from bench import *
b=Bench('../work/sim',load('proof_tile'))
print(len(b.arcs),[sum(a[2]==s for a in b.arcs) for s in (0,1,2)])
for r in b.rows(["B 6 4 4 1 0 0 1","U","R 7 1 0","R 15 1 0","J 3 1000 100","R 7 2 0","J 4 1000 100","R 7 2 0","B 6 4 4 2 500 300 1","R 7 5 0"]): print(r)
