# one system per process: emit a frozen table row (weights, constant, dual basis up to symmetry)
import sys; sys.path.insert(0,'.'); sys.dont_write_bytecode=True
from bridge5_fibre_pricing import *
tx=sys.argv[1]; L=parse(tx); n=max(L).bit_length(); r=solve_lp(L,n); O=r['oracle']; v=r['v']
D=lcm(*[a.denominator for a in r['w']+[v]]); w=[int(a*D) for a in r['w']]; c=int(v*D); g=gcd(c,*w)
P,tot=period(r); seen=set(); rows=[]
for G,k in P:
    if G in seen: continue
    seen|={O.act(s,G) for s in O.sp}; rows.append((hex(G),k))
print(' ("%s", %s, %d, %s, %d, %s),'%(tx,[x//g for x in w],c//g,'"%s"'%v,tot,rows))
print('#',tx,'gen',r['generated'],'rounds',r['rounds'],'nodes',r['nodes'],'final',r['final_nodes'],'maxpool',r['maxpool'],file=sys.stderr)
