"""Heuristic local search only. Certificates are recomputed using integers."""
import os
os.environ.update(CUDA_VISIBLE_DEVICES='',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
from pathlib import Path
import sys, time
import numpy as np
from scipy.optimize import fmin_l_bfgs_b
from concurrent.futures import ProcessPoolExecutor
table={(int(d),int(n)):float(t) for d,n,t,*_ in [s.split(',') for s in Path('prior_art/cohn.txt').read_text().splitlines()]}
def unit(x):
    return x/np.linalg.norm(x,axis=1)[:,None]
def val(x):
    a=unit(x)
    return (a@a.T-np.eye(len(a))).max()
def solve(x,t,scale,its):
    def obj(v):
        u=x+scale*v.reshape(x.shape)
        R=np.linalg.norm(u,axis=1)[:,None]
        u/=R
        e=u@u.T
        np.fill_diagonal(e,0.)
        e-=t
        np.maximum(e,0.,out=e)
        e/=scale
        g=e@u
        g-=(u*g).sum(axis=1)[:,None]*u
        return .25*np.einsum('ij,ij->',e,e),(g/R).ravel()
    y,loss,inf=fmin_l_bfgs_b(obj,np.zeros(x.size),factr=1,pgtol=1e-10,maxiter=its,m=12)
    return unit(x+scale*y.reshape(x.shape)),loss,inf['nit']
def worker(args):
    d,n,steps=args
    x=unit(np.loadtxt(f'prior_art/seeds/{d}-{n}.csv',delimiter=','))
    t=table[d,n]
    a=val(x)
    start=time.monotonic()
    gap=2e-12
    for k in range(6):
        u,f,it=solve(x,t-gap,gap,steps)
        b=val(u)
        print(d,n,k,'goal %.4g'%gap,'gain %.7g'%(t-b),'f %.3g'%f, it,'%.2fs'%(time.monotonic()-start),flush=True)
        if b<a and b<t-1.001e-12:
            x=u
            a=b
            np.savetxt(f'search/out/{d}-{n}.csv',u,delimiter=',',fmt='%.18g')
        if b>t-gap*.999: break
        gap*=10
if __name__=='__main__':
    tasks=[(d,n,int(sys.argv[1])) for s in sys.argv[2:] for d,lo,hi in [tuple(map(int,s.split('-')))] for n in range(lo,hi+1) if Path(f'prior_art/seeds/{d}-{n}.csv').exists()]
    with ProcessPoolExecutor(max_workers=5) as pool:
        list(pool.map(worker,tasks))
