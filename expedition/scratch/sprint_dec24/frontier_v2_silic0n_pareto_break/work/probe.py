import sys; sys.dont_write_bytecode=True
sys.path.insert(0,"[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike12_asynctile_nrz/deliverable")
import energy as e
from fractions import Fraction as F
e.configure(8)
A,S=e.ASYNC,e.SYNC
nets=[e.Nrz(e.load(A[0])),e.Nrz(e.load(A[1])),e.Sync(e.load(S[1])),e.Sync(e.load(S[2]))]
t=e.periodic("dense")[:400]
import itertools
# need closing accumulator: use full list
t=e.periodic("dense")
co=e.stationary(nets,t); n=len(t)
for net,c in zip(nets,co):
    print(net.top,"leaf",float(net.leaf),"sinks",net.sinks,"cells",len(net.nl["cells"]))
    for i,x in enumerate(c): print("  zeros",i,[round(v/n,1) for v in x])
for r in (0,25,35,50):
  for p in (0,.25,.5,.6,.75,.9,.95,.99,1):
    row=[]
    for net,c in zip(nets,co):
        m=[sum(F(p)**i*(1-F(p))**(3-i)*c[i][j] for i in range(4))/n for j in range(3)]
        row.append(float(e.cost(net,m,F(r,100),1,1)))
    print(r,p,[round(x,1) for x in row],"raw N/G",round(row[0]/row[2],4),"tag",round(row[1]/row[3],4))
