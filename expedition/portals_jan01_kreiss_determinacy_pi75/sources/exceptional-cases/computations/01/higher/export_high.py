"""Normalize the CHEVIE output and add reduction to F_65521."""
import json
import numpy as np
from pathlib import Path
p=65521
for n in (29,31,33,34):
    raw=Path(f"g{n}.raw").read_text().replace("\\\n","")
    V,words,sizes,T,params,ext,m,basis=json.loads(raw)
    assert words[0] in ("",[])
    words[0]=[]
    z=next(i for i in range(2,p) if pow(i,m,p)==1 and pow(i,2,p)!=1)
    def mod(x):
        return np.array(x,dtype=np.int64)@np.array([1,z],dtype=np.int64)%p
    gs=mod(V)
    tab=mod(T)
    ident=np.eye(gs.shape[-1],dtype=np.int64)
    assert np.all(gs@gs%p==ident)
    for j,w in enumerate(words):
        a=ident
        for i in w:
            assert 1<=i<=len(V)
            a=a@gs[i-1]%p
        assert np.trace(a)%p==tab[ext[1]-1,j]
    assert words[1]==[1] and tab[ext[1]-1,1]==len(ident)-2
    conj=np.array(T,dtype=np.int64)@np.array([1,pow(z,-1,p)],dtype=np.int64)%p
    assert np.all((tab*np.array(sizes)%p@conj.T-np.eye(len(T),dtype=np.int64)*sum(sizes))%p==0)
    data=dict(V=V,words=words,sizes=sizes,T=T,params=params,extRefl=ext,
              m=m,basis=basis,p=p,z=z,Vmod=gs.tolist(),Tmod=tab.tolist())
    Path(f"g{n}.json").write_text(json.dumps(data,separators=(",",":")))
    print(n,len(V),len(ident),m,z,len(T),sum(sizes),sizes[1],ext)
