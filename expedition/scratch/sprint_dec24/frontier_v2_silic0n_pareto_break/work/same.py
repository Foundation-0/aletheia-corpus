import sys,time; sys.dont_write_bytecode=True; sys.path.insert(0,'../deliverable')
from bench import *
b=Bench('./sim_old',load('proof_tile'))
L=["B 4 2 4 1 0 0 1"]+[x for s in range(12) for x in (f"L {s} 7",f"R 7 {s} 0",f"H {s} 20000 7",f"R 7 {s} 0")]
t=time.time(); r1=b.run(L); t1=time.time(); b.exe='./sim'; r2=b.run(L); print(r1==r2,len(r1),t1-t,time.time()-t1)
