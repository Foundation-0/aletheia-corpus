"""I/O, exact NumPy contractions and chain assembly, no searches."""
import json,sys
from pathlib import Path
from collections import Counter
import numpy as np

def save(file,x):
    Path(file).write_text(json.dumps(x,separators=(',',':'))+'\n')
def read(f):
    return json.loads(Path(f).read_text())
def tfile(f):
    rows=np.loadtxt(f,skiprows=1,dtype=np.int64)
    assert rows.shape==(int(Path(f).read_text().split()[0]),3)
    return rows
def tobits(X):
    return (X&1)@(1<<np.arange(25,dtype=np.int64))
def toarr(B):
    return (B[:,:,None]>>np.arange(25,dtype=np.int64))&1

eye=np.eye(5,dtype=np.int64)
T=np.einsum('jk,im,ln->ijklmn',eye,eye,eye).reshape(25,25,25)
def contract(X,integer):
    assert X.shape[1:]==(3,25) and X.dtype==np.int64 and np.max(np.abs(X))<=10
    assert np.all(np.any(X,axis=2))
    # <= 10^3 * 100 per coefficient, strictly inside int64.
    assert len(X)<=100
    R=np.einsum('ij,ik,il->jkl',X[:,0,:],X[:,1,:],X[:,2,:])-T
    assert not np.any(R if integer else R%2)
def chain(k):
    pre=next(Path('chains').glob(f'{489400+k}_s*_before.in'))
    B=tfile(pre)
    i,j=map(int,pre.with_suffix('.pair').read_text().split())
    Z=np.array(read(f'sym/{k}_r93_Z.json')['terms'],dtype=np.int64)
    binary=tobits(Z)
    assert len(Z)==93 and len(B)==96
    def rot(t,h):
        return 3+(t//3)*3+(t%3+h)%3
    pairs=[(rot(i,h),rot(j,h)) for h in range(3)]
    # Each pair has two equal masks. XOR along the third.
    X=np.zeros((96,3,25),dtype=np.int64)
    active=np.ones(96,dtype=bool)
    for a,b in pairs:active[[a,b]]=False
    for u in np.flatnonzero(active):
        h,=np.flatnonzero(np.all(binary==B[u],axis=1))
        X[u]=Z[h]
    for a,b in pairs:
        t,=np.flatnonzero(B[a]!=B[b])
        z=B[a].copy();z[t]^=B[b,t]
        h,=np.flatnonzero(np.all(binary==z,axis=1))
        X[a]=X[b]=Z[h]
        both=B[a,t]&B[b,t]
        X[a,t]=Z[h,t]*((B[a,t]>>np.arange(25))&1)+((both>>np.arange(25))&1)
        X[b,t]=Z[h,t]-X[a,t]
    assert np.array_equal(tobits(X),B)
    active[:]=True
    events=[]
    for h in range(4):
        R=96-h
        terms=X[active]
        contract(terms,True)
        contract(toarr(tobits(terms)),False)
        if h==3:assert Counter(map(tuple,tobits(terms)))==Counter(map(tuple,binary))
        dest=f'chains/{k}_step{h}_r{R}.json'
        save(dest,dict(rank=R,shape=[5]*3,ring="Z",source=str(pre),labels=np.flatnonzero(active).tolist(),terms=terms.tolist(),terms_bitmasks=tobits(terms).tolist(),integer_errors=0,binary_errors=0,equations=15625))
        if h==3:break
        a,b=pairs[h]
        t,=np.flatnonzero(B[a]!=B[b])
        for c in range(3):
            if c!=t:assert np.array_equal(X[a,c],X[b,c])
        events.append(dict(keep=a,erase=b,add_mode=int(t)))
        X[a,t]+=X[b,t];active[b]=False
    save(f'chains/{k}_chain.json',dict(precursor=str(pre),binary_orbit_pair=[i,j],steps=events,end=f'sym/{k}_r93_Z.json'))
    print(pre,events,'all integer and F2 contractions passed')
for x in sorted(Path('sym').glob('*.in'))+sorted(Path('lower_runs').glob('*.in')):
    B=tfile(x);assert np.array_equal(B,read(x.with_suffix('.json'))['terms_bitmasks'])
    contract(toarr(B),False)
    f=x.with_name(x.stem+'_Z.json');X=np.array(read(f)['terms'],dtype=np.int64)
    assert np.array_equal(tobits(X),B)
    contract(X,True)
    print(x,'binary+integer errors=0/15625',Counter(X.ravel().tolist()))
for f in sorted(Path('hits').glob('*.json'))+[Path('pilot_r95.json')]:
    contract(toarr(np.array(read(f)['terms_bitmasks'],dtype=np.int64)),False)
for k in (12,17,19):chain(k)
