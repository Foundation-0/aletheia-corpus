from pathlib import Path
import json, itertools, collections
def read(path):
    with open(path) as f:
        r,*d=map(int,next(f).split())
        X=[tuple(map(int,l.split())) for l in f]
        assert len(X)==r
        return X
def verify(F,n,X):
    assert len(F)==len(X)
    assert all([len(v) for v in f]==[n*n,n*5,n*5] for f in F)
    assert all(type(v)==int for f in F for u in f for v in u)
    assert [tuple(sum((x&1)<<j for j,x in enumerate(v)) for v in f) for f in F]==X
    cnt=0
    for a,b,c in itertools.product(range(n*n),range(n*5),range(n*5)):
        got=sum(u[a]*v[b]*w[c] for u,v,w in F)
        cnt+=got!=int(a%n==b//5 and c==a//n*5+b%5)
    print('integer errors',cnt,'/',n**4*25,collections.Counter(x for f in F for v in f for x in v))
    assert cnt==0
if __name__=='__main__':
    F=json.load(open(next(Path('../../portals_dec31_fmm_budnitz').glob('astra121_flip_witt*/integer_445_rank63.json'))))['terms']
    for f in F:f[2]=[f[2][4*k+i] for i in range(4) for k in range(5)]
    verify(F,4,read('control_0_4.in'))
