"""Discovery and rationalization only. Run under the single-thread settings in johnson.md."""
from solve import make,solve,lin
from pathlib import Path
from collections import Counter
from math import isfinite
import json,sys

def minors(A):
    n=len(A)
    prev=1
    B=[row[:] for row in A]
    result=[]
    for i in range(n):
        pivot=B[i][i]
        if pivot<=0: return None
        result.append(pivot)
        for j in range(i+1,n):
            for k in range(i+1,n):
                B[j][k]=(pivot*B[j][k]-B[i][k]*B[j][i])//prev
        prev=pivot
    return result

def certify(n,d,w,M):
    x=make(n,d,w,M,'bs')
    stat,z,_=solve(x)
    if 'Infeasible' not in stat:return None,stat
    scale=10**40
    values=iter(round(float(t)*scale) for t in z)
    eq=[next(values) for row in x.E]
    iq=[max(0,next(values)) for row in x.I]
    terms=list(zip(eq+iq,x.E+x.I))
    obj=dict(size=[n,d,w,M],dual_eq=eq,nonnegative=iq[:len(x.keys)-1],global_harmonics=iq[len(x.keys)-1:len(x.keys)-1+w],splits=list(zip(x.split_labels,iq[len(x.keys)-1+w:])),psd=[])
    for (m,rows),(a,b,flag) in zip(x.B,x.block_labels,strict=True):
        if flag:raise ValueError('unexpected outside block')
        A=[[0]*m for i in range(m)]
        for j in range(m):
            for i in range(j+1):
                A[i][j]=A[j][i]=next(values)//(1 if i==j else 2)
        shift=1
        while not (p:=minors(A)):
            for j in range(m):A[j][j]+=shift
            shift*=10
        obj['psd'].append([a,b,A,p])
        terms.extend(zip([A[j][i]*(1 if i==j else 2) for j in range(m) for i in range(j+1)],rows))
    c=lin(*terms)
    cnt=Counter(h for i,j,k,t,h in x.triples)
    h=max([0]+[-(-t//cnt[i]) for i,t in c.items() if i>=len(eq)])
    h0=max(c.get(i,0)+(M-2)*h for i in range(1,len(eq)))
    obj['dual_eq'][0]-=h0
    for i in range(1,len(eq)):obj['dual_eq'][i]-=h
    c=lin(*terms,(-h0,x.E[0]),*[(-h,e) for e in x.E[1:]])
    if any(t>0 for i,t in c.items() if i): raise ValueError('postprocessing failure')
    if c.get(0,0)>=0:return None,('residual',c[0]/scale)
    obj['margin']=-c[0]
    return obj,'certified'

if __name__=='__main__':
    for line in sys.stdin:
        if not line.strip():continue
        n,d,w,old=map(int,line.split())
        M=old
        best=None
        for step in (1,2,4,8,16,32,64,128,256,512,1024):
            out,stat=certify(n,d,w,M)
            print(n,d,w,old,M,stat,flush=True)
            if not out: break
            best=out;M-=step
        if not best:continue
        while M+1<best['size'][-1]:
            mid=(M+best['size'][-1])//2
            out,stat=certify(n,d,w,mid)
            print(n,d,w,old,mid,stat,flush=True)
            if not out:M=mid
            else:best=out
        best['prior']=old
        Path(f'johnson/A{n}_{d}_{w}.json').write_text(json.dumps(best,separators=(',',':'))+'\n')
        print('FINAL',n,d,w,old,M,flush=True)
