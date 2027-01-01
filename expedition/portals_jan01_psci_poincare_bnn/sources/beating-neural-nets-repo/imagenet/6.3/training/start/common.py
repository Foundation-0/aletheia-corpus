"""Shared row audits, raw-cache access and paired dev evidence."""
import os,sys,json,time
from pathlib import Path
import numpy as np
import torch as t
t.set_grad_enabled(False)
t.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
t.manual_seed(0)
np.random.seed(0)
sys.path.append("seed")
import sample as s,fast as orig, fit
order=fit.order
assert np.array_equal(np.sort(order[:16000]),np.sort(s.dev))
assert np.array_equal(np.sort(order[16000:]),np.sort(s.fit))
assert len(order)==1261167 and len(s.fit)==1245167
dev=order[:16000]
D=240864
start=time.monotonic()
def log(*args):
    print('%7.2f'%(time.monotonic()-start),*args,flush=True)
def arrays(final=False,name="detail",d=D,n=None):
    out=[]
    if not n:n=len(order)
    for i in range(2+int(final)):
        a,b=(n*i//2,n*(i+1)//2) if i<2 else (n,n+20000)
        f=f"{name}{i}.i8"
        assert os.path.getsize(f)==(b-a)*d,(f,a,b,d)
        if i<2:
            st=json.load(open(f"{name}{i}.json"))
            assert [st[k] for k in ["start","stop","dim","n"]]==[a,b,d,n-16000]
        out.append(t.from_numpy(np.memmap(f,mode="c",dtype="i1",shape=(b-a,d))))
    return out
def full_order(final):
    if not final:return order[16000:]
    ids=s.index['extra']
    assert np.array_equal(ids,np.arange(len(order),1281167))
    allrows=np.r_[order,ids]
    assert len(allrows)==len(s.y)==1281167 and np.array_equal(np.sort(allrows),np.arange(len(s.y)))
    return allrows
def seedstate(dev):
    return t.load('initial/data.pt',map_location=dev,weights_only=True)
def ranks(x):
    assert t.isfinite(x).all()
    return x.topk(5).indices.cpu().numpy().astype('i2')
def pair(tag,a,b,n=None,row=None,detail=False):
    row=dev if row is None else row
    assert np.array_equal(dev[:len(row)],row)
    if isinstance(a,t.Tensor):a=ranks(a)
    if isinstance(b,t.Tensor):b=ranks(b)
    for x in (a,b):
        assert x.shape==(len(row),5) and x.dtype.kind in 'iu' and x.min()>=0 and x.max()<=999
        assert (np.diff(np.sort(x,axis=1),axis=1)>0).all()
    path='pair_'+tag+'.npz' if tag!='contrast' else 'contrast.npz'
    np.savez_compressed(path,row=row,before=a,after=b)
    s.score(b,row,a,tag+' fit='+str(n or len(s.fit)))
    if detail:
        y=s.y[row]
        same=(a[:,0]==b[:,0]);change=np.flatnonzero(~same)
        wrong=(a[:,0]!=y)
        print("changed",len(change),"double wrong, same/different",np.sum(same&wrong),np.sum(~same&wrong&(b[:,0]!=y)))
        for label,mask in [('gain',wrong&(b[:,0]==y)),('loss',~wrong&(b[:,0]!=y))]:
            print(label,'(row y from to)',np.stack([x[mask][:8] for x in (row,y,a[:,0],b[:,0])],1).tolist())
    return b
