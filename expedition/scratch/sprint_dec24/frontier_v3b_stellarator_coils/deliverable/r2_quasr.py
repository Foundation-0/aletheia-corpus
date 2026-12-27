"""Offline screening of the 371701-row QUASR Navigator index. No unpickling."""
import pickletools,sys,hashlib,json
from pathlib import Path
import numpy as np
SHA='00395f5b11461ec02e287ba500ebceccda53cb1f3b2bfae842f7362fdc9fe1ad'
def screen(path):
    raw=path.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=SHA:
        raise ValueError('different database snapshot or layout')
    blocks=[a for op,a,_ in pickletools.genops(raw) if op.name=='BYTEARRAY8']
    cols=np.vstack([np.frombuffer(b,'<'+t+'8').reshape(-1,371701)
                    for b,t in zip(blocks,'fifififi')])
    q,L,limit,io,k,msc,n,fp,A,idx,r,ns,V,H=cols
    results=dict(index_sha256=SHA,devices=len(A))
    for nc in (2,3,4):
        base=(fp==2)&(n==nc)&(H==0)
        mask=base&(abs(A-5.91)<=1)&(abs(abs(io)-.42)<=.05)
        subset=mask&(L<=63.3)&(k<=3.01)
        i=np.flatnonzero(mask)
        items=[]
        for j in [*i[np.argsort(q[i])[:5]],*np.flatnonzero(subset)]:
            items.append(dict(public_ID=int(idx[j]),index_qs=q[j],length=L[j],threshold=limit[j],
                              kappa=k[j],mean_iota=io[j],aspect=A[j],nsurfaces=int(ns[j])))
        results[str(nc*4)]=dict(QA=int(base.sum()),near=int(mask.sum()),also_short_low_k=int(subset.sum()),lowest=items)
    return results
if __name__=='__main__':
    print(json.dumps(screen(Path(sys.argv[1])),indent=1))
