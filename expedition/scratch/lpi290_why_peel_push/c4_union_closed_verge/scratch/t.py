import sys,time; sys.path.insert(0,'.'); sys.dont_write_bytecode=True
from bridge5_fibre_pricing import *
def S(*x): return [sum(1<<int(c)-1 for c in s) for s in x]
for L,n,w,v in [(S('123','124'),4,[31,31,24,24],54),(S('123','124'),4,[31,31,24,24],Fr(5401,100)),(S('123','145'),5,[41,25,25,25,25],69),(S('123','145'),5,[41,25,25,25,25],70),(S('123','145'),5,[1]*5,Fr(5,2)),
 (S('123','145','246'),6,[1]*6,3),(S('123','124','156'),6,[1]*6,3),(S('123','145','167'),7,[3]+[2]*6,Fr(15,2))]:
    o=Oracle(L,n); t=time.time(); r=o.solve(w,v,node_cap=100000); print(L,len(o.auts),r[0],r[1] and is_fibre(r[1],L,n),o.nodes,round(time.time()-t,2),flush=True)
