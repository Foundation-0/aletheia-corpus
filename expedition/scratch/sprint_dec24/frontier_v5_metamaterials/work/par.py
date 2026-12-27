import sys; sys.path.insert(0,'.')
from geom import *
import time, concurrent.futures as cf, os
MAT=(1.0,0.002,0.01,0.2,0.05,1)
def summarize(name,g,r,mat,mode):
    h=r['h'];V=g['W']*g['H'];rho=density(g);sy=mat[1]
    if len(h)<3: return name+' EMPTY '+r['err']
    s=h[:,1]/V; i=np.argmax(np.abs(s)); pk=abs(s[i]); en=np.trapezoid(h[:,1],h[:,0])/V
    e=h[1,1]/h[1,0]/V
    dc=0
    for a,b in zip(h[:-1],h[1:]):
        pass
    # cascade drop at frozen grips
    j=1
    while j<len(h):
        if h[j,8]==1:
            k=j
            while k+1<len(h) and h[k+1,8]==1: k+=1
            dc=max(dc,(h[j-1,1]-h[k,1])/V/pk); j=k+1
        else: j+=1
    b=h[-1]; bal=(np.trapezoid(h[:,1],h[:,0])-(b[3]+b[4]+b[5]+b[6]))/(np.trapezoid(h[:,1],h[:,0]))
    return f"{name:26s} {mode[:4]} rho {rho:.4f} E/EHS {e/(rho/(3-2*rho)):.3f} pk/(sy rho) {pk/(sy*rho):.3f} @ {h[i,0]:.3f} end {h[-1,0]:.3f} nb {int(h[-1,2])} SEA/(sy rho) {en/(sy*rho):.4f} drop {dc:.2f} ebal {bal:+.3f} fail{r['fail']} {r['err'][:60]}"
def job(a):
    name,g,mode,mat,ctl,ne,to=a
    try: r=run(solver_input(g,mode,mat,ctl,ne),timeout=to)
    except subprocess.TimeoutExpired as e:
        return name+' '+mode+' TIMEOUT',None
    return summarize(name,g,r,mat,mode),r
def go(jobs,w=8):
    out={}
    with cf.ThreadPoolExecutor(w) as ex:
        fs={ex.submit(job,j):j for j in jobs}
        for f in cf.as_completed(fs):
            s,r=f.result(); print(s,flush=True); out[(fs[f][0],fs[f][2])]=r
    return out
