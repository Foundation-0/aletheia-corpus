"""Optional generators for the additional walks logged in search_runs.tsv.
Run after prepare.py, in the disposable working directory with the indicated walks.
"""
import json
from pathlib import Path
from random import Random
from subprocess import run
from collections import Counter
import sys
import numpy as np
from basis import write
from lifting import T,read,lift
from orbit_scan import terse
from rational import term, Q, fano_start, raw, export

def variants(k):
    B=read(k+'0')
    n=B.shape[2]
    t=T(B).reshape(n,n,n)
    v=np.eye(n,dtype=int)
    for seed in range(1,5):
        rng=Random(125+seed)
        L=[]
        D=np.array([t[i,i,:] for i in range(n)])
        for i in range(n):
            for j in range(i+1,n):
                a=rng.choice([-1,1])
                b=a if k=='O29' and i==0 else -a
                L.append(np.stack([v[i]+a*v[j],v[i]+b*v[j],b*t[i,j]]))
                D[i]-=b*t[i,j]
                D[j]-=a*t[i,j]
        for i in range(n):
            L.append(np.stack([v[i],v[i],D[i]]))
        if (T(np.array(L))!=T(B)).any() or np.max(np.abs(L))>1:
            raise ValueError(k)
        write('variant'+k+str(seed),np.array(L))

def extensions():
    D=json.loads(Path('D.json').read_bytes())
    for k,f in [('ext21','sF24-5.21'),('ext22','sF24-3.22'),('ext24','F240')]:
        L=[term(Q(1),*row) for row in read(f).tolist()]
        write(k,np.array([r[1:] for r in export(fano_start(L,raw(D['O24'])))]))
    for f in ('O29-2.28','sO29-3.28'):
        B=read(f)
        R=terse(B.transpose(1,0,2),T(B).reshape(8,8,8)).transpose(1,0,2)
        write('spin'+f,R)

def sample(k):
    A=read(k+'0')
    r={'Z22':21,'O29':27,'F24':23}[k]
    Path('bin').mkdir(exist_ok=True)
    count=Counter()
    for s in range(1400):
        inp=k+'0' if s%2==0 else 'fresh'+k
        base='bin/'+k+'_'+str(s)
        with open(inp) as stream:
            run(['./walk','2',str(4651+s),base,'1000','-2',str(r),'10'],
                stdin=stream,capture_output=True,check=True)
        path=base+'.'+str(r)
        if not Path(path).exists():
            count[-1]+=1
            continue
        h=lift(A,read(path)%2,2,False)
        if h:print('possible',s,h,flush=True)
        count[h]+=1
    print('total',count)

if __name__=='__main__':
    if len(sys.argv)>1:
        sample(sys.argv[1])
    else:
        variants('O29')
        variants('F24')
        extensions()
