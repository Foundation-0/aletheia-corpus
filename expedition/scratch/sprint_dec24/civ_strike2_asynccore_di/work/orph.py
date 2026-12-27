import sys,json
sys.path.insert(0,'.'); import yosys_verify_asynccore as v
# exhaustive over 65536 pairs: gates whose rise is not acknowledged by any reader in some DATA state
nl=json.load(open('netlists/di_cca8.json')); c=v.Core(nl,['a','b']); N=1<<16; M=(1<<N)-1
def pat(k): 
    b=((1<<(1<<k))-1)<<(1<<k); w=2<<k
    while w<N: b|=b<<w; w*=2
    return b
bits=[pat(k) for k in range(16)]
def rail(i):
    o,i=(0,i) if i<16 else (8,i-16); d,vv=i//4,i%4
    p=bits[o+2*d] if vv&1 else M^bits[o+2*d]; q=bits[o+2*d+1] if vv&2 else M^bits[o+2*d+1]; return p&q
F,_=v.deviation(c,'x','s')
nulls,get=c.null_values(); n=len(c.gates); val=[None]*n; X=[rail(i) for i in range(32)]
import re
def ev(i):
    if val[i] is None:
        for m in set(map(int,re.findall(r's\[(\d+)\]',F[i]))): ev(m)
        val[i]=eval(F[i],{'s':val,'x':X})
for i in range(n): ev(i)
rd={}
for i,(t,p) in enumerate(c.gates):
    for j,b in enumerate(p): rd.setdefault(c.src[b],[]).append((i,j))
outs={c.src[b] for p in ('s','cout','done') for b in c.ports[p]}
bad=0
for k in range(n):
    if c.src[c.ports["done"][0]]==("s",k): continue
    save=val[k]; un=val[k]
    for i,_ in rd.get(('s',k),[]):
        s2=list(val); s2[k]=0; o=eval(F[i],{'s':s2,'x':X}); un&=~(val[i]&~o)
    if un: print('orphan gate',k,c.gates[k][0],'null',nulls[k],'pairs',un.bit_count(),'readers',[(i,c.gates[i][0],F[i]) for i,_ in rd.get(('s',k),[])],'drives F=',F[k]); bad+=1
print('orphans',bad)
