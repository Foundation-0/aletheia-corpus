"""Design optimiser: minimise SEC subject to a membrane-area cap (offline; designs are frozen in JSON)."""
import sys,time,json,math; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v7_desalination_zld/deliverable')
import numpy as np
sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v7_desalination_zld/work')
import fast; fast.on()
from coupled_oaro_zld_solver import *
from scipy.optimize import minimize
HOLD=0.05
FAST=dict(n=12,na=2)
def dec_ro(x,ph): return dict(m_ro=x[0],P=75.0)
def dec_batch(x,ph): return dict(m_ro=x[0],j=x[1]*10,hold=HOLD)
def mk_casc(N):
    def dec(x,ph):
        # fractions of descending molality
        m=M_BRINE; mi=[]
        for k in range(N):
            m*=x[1+k]; mi.append(m*1.0)
        return dict(P=75.0,sweep_ratio=x[0],m_in=mi[::-1])
    return dec
def mk_hyb(K,taper=True,bleed=True,offset=True,iso=True,front='batch',mtop=False):
    def dec(x,ph):
        it=iter(x); mt=M_BRINE
        if mtop: mt=min(M_BRINE,M_BRINE*next(it))
        f=dict(m_top=mt,front=front,isohaline=iso,hold=HOLD)
        if front=='batch': f['j']=next(it)*10
        else: f['P_ro']=75.0
        m=mt; secs=[]
        for k in range(K):
            mlo=m*next(it)
            sec=dict(m_lo=mlo,P=75.0,sweeps=[],bleed=0.0)
            if k==0 or taper:
                w=next(it)
                pos=next(it) if offset else 1.0
                if w>1e-4: sec['sweeps'].append([w,mlo+(m-mlo)*min(1.0,pos)])
            if bleed and k<K-1:
                b=next(it); sec['bleed']=max(0.0,b)
            secs.append(sec); m=mlo
        f['sections']=secs
        return f
    return dec
def evalx(arch,dec,x,ph,cap,lb,ub,res=FAST):
    if np.any(x<lb) or np.any(x>ub):
        v=np.sum(np.maximum(lb-x,0)+np.maximum(x-ub,0)); x=np.clip(x,lb,ub); pen=20*v
    else: pen=0.
    try: r=ARCH[arch](ph,dec(x,ph),**res)
    except (Infeasible,ZeroDivisionError,ValueError,OverflowError): return 1e3+pen,None
    a=r['membrane_area']
    return r['SEC']+pen+ (3.0*(a/cap-1)+ 20*(a/cap-1)**2 if a>cap else 0)*1.0 ,r
def optimise(arch,dec,starts,lb,ub,ph,cap,seed=0,rounds=3,maxfev=500,rand=60,res=FAST):
    lb=np.array(lb,float);ub=np.array(ub,float); rng=np.random.default_rng(seed)
    f=lambda x:evalx(arch,dec,np.asarray(x),ph,cap,lb,ub,res)[0]
    pool=[np.array(s,float) for s in starts]
    pool+= [lb+(ub-lb)*rng.random(len(lb)) for _ in range(rand)]
    pool+= [np.clip(pool[i%max(1,len(starts))]+0.12*(ub-lb)*rng.standard_normal(len(lb)),lb,ub) for i in range(rand//2)] if starts else []
    sc=sorted(((f(x),i) for i,x in enumerate(pool)))
    best=(1e9,None)
    for s,i in sc[:2]:
        x=pool[i]
        if s>=1e3: continue
        for r in range(rounds):
            o=minimize(f,x,method='Nelder-Mead',options=dict(maxfev=maxfev,xatol=1e-5,fatol=1e-6,adaptive=True,initial_simplex=None))
            x=o.x
            if o.fun<best[0]: best=(o.fun,np.clip(o.x,lb,ub))
    if best[1] is None: return None
    v,r=evalx(arch,dec,best[1],ph,cap,lb,ub,res)
    return dict(f=float(v),x=[float(t) for t in best[1]],design=dec(best[1],ph),SEC=r['SEC'],area=r['membrane_area'],r=r)
