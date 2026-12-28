from common import *
import pickle,sys
mode=int(sys.argv[1]) if len(sys.argv)>1 else 0
S=slices(mode)
M=[mat(S,x) for x in range(256)]
rows=lambda m:[(m>>(8*j))&255 for j in range(8)]
def cols(m): return [sum(((m>>(8*j+k))&1)<<j for j in range(8)) for k in range(8)]
R=[mrank(M[x]) for x in range(256)]
# subspaces as sorted element sets -> mask
def elems_mask(E):
    s=0
    for e in E: s|=1<<e
    return s
levels={0:{1:[]}}  # mask -> basis
for d in range(1,9):
    nxt={}
    for mask,basis in levels[d-1].items():
        for x in range(1,256):
            if not (mask>>x)&1:
                # new mask
                nm=mask
                m=mask
                while m:
                    e=(m&-m).bit_length()-1; m&=m-1
                    nm|=1<<(e^x)
                if nm not in nxt: nxt[nm]=basis+[x]
    levels[d]=nxt
    print(d,len(nxt),flush=True)
info={}
for d in range(1,9):
    for mask,basis in levels[d].items():
        rb=rank_rows([c for x in basis for c in cols(M[x])])  # column space dim
        rc=rank_rows([r for x in basis for r in rows(M[x])])
        el=[e for e in range(1,256) if mask>>e&1]
        avg=sum(R[e] for e in el)
        info[mask]=(d,basis,rb,rc,avg)
pickle.dump((R,info),open(f'sub{mode}.pkl','wb'))
from collections import Counter
for d in range(1,9):
    print(d,Counter(max(v[2],v[3]) for v in info.values() if v[0]==d))
