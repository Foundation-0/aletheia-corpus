"""Read the full fit, or the authorized extension, in two host banks."""
from systems import *
def bank(i,meta,rows,name,lo):
    chunks=[0] if i==0 else list(range(1,len(meta)))
    off=(len(meta[0])-lo) if i else 0
    n=sum(len(meta[k]) for k in chunks)-(0 if i else lo)
    d=meta[0].size(1)
    data=np.empty((n,d),dtype='i1')
    pos=0
    for k in chunks:
        skip=lo if not k else 0
        a=len(meta[k])-skip
        with open(f'{name}{k}.i8','rb',buffering=0) as f:
            f.seek(d*skip)
            dest=memoryview(data[pos:pos+a]).cast('B')
            while len(dest):
                take=f.readinto(dest[:2**29])
                assert take>0
                dest=dest[take:]
            assert not f.read(1)
        pos+=a
    assert pos==n
    x=t.from_numpy(data)
    y=t.tensor(s.y[rows[off:off+n]],device='cuda')
    assert len(y)==n
    log('in memory',i,n)
    u=t.zeros(d,device='cuda')
    for z in x.split(8192):u+=z.cuda().sum(0,dtype=t.float32)
    return x,y,u,len(rows)

def dataset(final=False,name="detail",dim=D):
    rows=full_order(final)
    meta=arrays(final,name,dim)
    cache=both(bank,meta,rows,name,0 if final else 16000)
    mu=(cache[0][2]+cache[1][2].to(0))/len(rows)
    y=t.cat([b[1].to(0) for b in cache])
    cnt=t.bincount(y,minlength=1000).float()
    assert np.array_equal(y.cpu().numpy(),s.y[rows]) and cnt.min()>0
    assert np.array_equal(cnt.cpu().numpy(),np.bincount(s.y[rows],minlength=1000))
    assert mu.isfinite().all()
    q=None if final else fit.unitblocks(meta[0][:16000].cuda(),mu)
    return cache,mu,y,cnt,q
