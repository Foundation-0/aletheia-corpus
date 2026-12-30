import sys;sys.path.insert(0,'search')
from ent import *
name,nov,b,eta=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4])
D={'8':R1+H1+H2+T1,'10':R1+R2+H1+H2+T1,'12':R1+R2+H1+H2+T1+H3,'12b':R1+R2+H1+H2+T1+R3,'14':R1+R2+H1+H2+T1+H3+R3}
s=Ent(D[name]+[c0],nov);solve(s,b,eta,tmax=float(sys.argv[5]))
