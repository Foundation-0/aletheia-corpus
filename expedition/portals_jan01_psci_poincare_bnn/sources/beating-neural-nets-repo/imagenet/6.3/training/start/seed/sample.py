from PIL import Image
import numpy as np
import os,io,time
from functools import lru_cache
import multiprocessing as mp
from concurrent.futures import ProcessPoolExecutor
index=dict(np.load('data/index.npz'))
y=index['y'].astype(np.int64)
end=index['end'].astype(np.int64)
dev=index['dev'].astype(np.int64)
fit=index['fit'].astype(np.int64)
def subset(name,n):
    ids=fit if name=='fit' else dev
    if n<0: return np.sort(ids)
    rng=np.random.default_rng(0)
    p=rng.permutation(ids)
    q=p[np.argsort(y[p],kind='stable')]
    counts=np.bincount(y[q],minlength=1000)
    assert min(counts)>=n
    return np.sort(q[np.arange(len(q))-np.repeat(counts.cumsum()-counts,counts)<n])
@lru_cache(12)
def shard(j):
    return open(f'data/{j:04d}.bin','rb',buffering=0)
def raw(i):
    a=int(end[i-1]) if i%1000 else 0
    handle=shard(i//1000)
    return os.pread(handle.fileno(),int(end[i])-a,a)
def photo(i):
    with Image.open(io.BytesIO(raw(i))) as im:
        return im.convert('RGB')
def resize(im,size):
    w,h=im.size
    m=min(w,h)
    l=(w-m)//2
    t=(h-m)//2
    return np.asarray(im.resize((size,size),Image.Resampling.BILINEAR,box=(l,t,l+m,t+m)))
def getbatch(inp):
    ids,size=inp
    return np.stack([resize(photo(i),size) for i in ids])
def read(ids,size,bs=64,workers=32):
    with ProcessPoolExecutor(workers,mp_context=mp.get_context("fork")) as pool:
        from collections import deque
        pending=deque()
        for i in range(0,len(ids),bs):
            pending.append(pool.submit(getbatch,(ids[i:i+bs],size)))
            if len(pending)>=workers*2:
                yield pending.popleft().result()
        for f in pending:
            yield f.result()
def score(pred,rows,prev=None,name=''):
    truth=y[rows,None]
    hit=(pred==truth)
    a=hit[:,0]
    b=hit.any(1)
    print(name,len(rows),'%.3f/%.3f'%(100*a.mean(),100*b.mean()),'hit,near,miss',a.sum(),(b&~a).sum(),(~b).sum(),end=' ')
    if prev is not None:
        z=prev==truth
        c=z[:,0]
        print('+/-',(a&~c).sum(),(~a&c).sum(),'from near/miss',(a&~c&z.any(1)).sum(),(a&~z.any(1)).sum(),'both fail',(~a&~c).sum(),end='')
    print(flush=True)
