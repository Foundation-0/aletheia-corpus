import sys
from ex4 import *
from ex2 import Pok,surplus
import pickle
d=int(sys.argv[1]); R={}
E=[t for t in viol(d) if Pok(d,t)]
for t in E:
    k=len(t); R.setdefault(k,{}).setdefault(surplus(d,t),t)
out=[]
for k in sorted(R):
    S=sorted(R[k]); M=S[-1]; gaps=[s for s in range(M+1) if s not in R[k]]
    out.append(f"k={k}: max s={M} {R[k][M]} gaps={gaps[:14]}")
print(d,len(E)," | ".join(out))
