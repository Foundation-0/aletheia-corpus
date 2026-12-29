import sys
import holo
from holo import *
from twin_defs import *
N=int(sys.argv[1]); w=2; a=[0,1]; b=[0,-2%N]
E=edges(base(w)); volt=[(a+b)[i%4] for i in range(8)]
L=lift(E,volt,N); PL=paths(L)
r=solve(L,4,list(PL.values()))
print('N',N,'unrestricted depth 4 on cover:',r[0], r[1] if N==4 else '',flush=True)
