import math
import numpy as np
import json

def require(flag,message):
    if not flag:
        raise ValueError(message)

N = 24
indices = np.random.default_rng(421).integers(0,N,(4096,N))
tests = {}
def contrast(key,x,y):
    require(len(x)==len(y)==N and np.all(y>0),key)
    a,b = np.sum(x<y).item(),np.sum(x>y).item()
    p = sum(math.comb(a+b,j) for j in range(a,a+b+1))/2**(a+b)
    ci = np.quantile(x[indices].sum(1)/y[indices].sum(1),[.025,.975])
    tests[key] = dict(ratio=x.sum()/y.sum(),ci=ci.tolist(),p=p,wins=a,ties=N-a-b,
                      paired=(x/y).tolist())

def holm():
    p = 0.
    for i,t in enumerate(sorted(tests.values(),key=lambda t:t['p'])):
        p = max(p,min(1.,t['p']*(len(tests)-i)))
        t.update(holm=p,passed=bool(p<=.05 and t['ci'][1]<1 and t['ratio']<1))

def emit(**data):
    print(json.dumps(data,allow_nan=False,sort_keys=True,separators=(',',':')))

if __name__=='__main__':
    contrast('strict',np.ones(N),np.full(N,2.))
    contrast('tie',np.ones(N),np.ones(N))
    holm()
    require(tests['strict']['holm']==2/2**N and tests['tie']['p']==1 and
            tests['strict']['ci']==[.5,.5] and tests['tie']['ties']==N,'paired self-test')
    emit(tests=tests)
