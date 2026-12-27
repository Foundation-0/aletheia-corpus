from jobs import *
import opt
S4={'S_um':400.}
def H(): return [b for b in [json.loads(l) for l in open(DB)] if b['ph']==S4 and b['cap']==14.]
# hyb x: [j, r1,w1,o1,b1, r2,w2,o2,b2, r3,w3,o3]
def full(b):
    x=b['x']; n=b['nm']
    if n=='hyb' or n=='noiso': return x
    if n=='hybm': return x[1:]
    if n=='nobleed': return x[:4]+[0.]+x[4:7]+[0.]+x[7:]
    if n=='notaper': return x[:4]+[0.]+[x[4],0.,.8,0.]+[x[5],0.,.8]
    if n=='nooffset': return [x[0],x[1],x[2],1.,x[3],x[4],x[5],1.,x[6],x[7],x[8],1.]
def down(x,n):
    if n in('hyb','noiso'): return x
    if n=='hybm': return [1.]+x
    if n=='nobleed': return x[:4]+x[5:8]+x[9:]
    if n=='notaper': return x[:4]+[x[5],x[9]]
    if n=='nooffset': return [x[0],x[1],x[2],x[4],x[5],x[6],x[8],x[9],x[10]]
    if n=='hyb4': return x[:9]+[x[9]**.5,x[10],x[11],0.]+[x[9]**.5,0.,.8]
def job(a):
    if a[0]!='MIN': return run(a)
    _,nm,S,x0s=a; ph=Phys(S_um=S); t=time.time()
    if nm[:3]=='cas':
        N=int(nm[3:]); dec=mk_casc(N); ar='cascade'; lb,ub=np.array([.05]+[.3]*N),np.array([.9]+[.98]*N); st=[[s]+[(1.45/4.69)**(1/N)]*N for s in (.35,.5)]
    else:
        v=VARS['hyb']; dec=mk_hyb(*v); ar='hybrid'; lb,ub=map(np.array,hybspec(3,True,True,True,'batch',False)); st=x0s
        ub=ub.copy(); ub[0]=6.
    def f(x):
        p=np.sum(np.maximum(lb-x,0)+np.maximum(x-ub,0)); 
        try: r=ARCH[ar](ph,dec(np.clip(x,lb,ub),ph),**FAST); return r['membrane_area']+50*p
        except (Infeasible,ZeroDivisionError,ValueError,OverflowError): return 1e3
    b=(1e9,None)
    for s in st:
        x=np.array(s)
        for _ in range(3):
            o=minimize(f,x,method='Nelder-Mead',options=dict(maxfev=350,adaptive=True,xatol=1e-5,fatol=1e-5)); x=o.x
        if o.fun<b[0]: b=(o.fun,x)
    r=ARCH[ar](ph,dec(np.clip(b[1],lb,ub),ph),**FAST) if b[0]<900 else None
    print('MINAREA %s S=%g area %.3f SEC %.3f [%.0fs]'%(nm,S,b[0],r['SEC'] if r else -1,time.time()-t),flush=True)
    return dict(kind='minarea',nm=nm,S=S,area=b[0],SEC=r and r['SEC'],design=dec(np.clip(b[1],lb,ub),ph),arch=ar)
if __name__=='__main__':
    P=[full(b) for b in H() if b['nm'] in('hyb','noiso','hybm','nobleed','notaper','nooffset')]
    J=[(n,14.,S4,[down(x,n) for x in P],3,350,11) for n in ('hyb','hybm','nobleed','notaper','nooffset','noiso','hyb4')]
    x6=[1.5,.624,1.447,.642,.137,.759,.035,.741,.435,.579,.445,.07]
    J=[('MIN',n,float(S),[x6]) for n in ('cas2','cas3','cas4','hyb') for S in (200,400,600,800,1000)]+J
    with Pool(11) as p, open(DB,'a') as fh, open('minarea.jsonl','w') as mh:
        for r in p.imap_unordered(job,J):
            if isinstance(r,dict): mh.write(json.dumps(r)+'\n'); continue
            nm,cap,phk,o,dt=r
            fh.write(json.dumps(dict(nm=nm,cap=cap,ph=phk,**o))+'\n'); print('%s SEC %.4f area %.2f mvr %.4f [%.0f]'%(nm,o['SEC'],o['area'],o['mvr'],dt),flush=True)
