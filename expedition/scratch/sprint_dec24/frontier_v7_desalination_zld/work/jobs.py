import sys; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v7_desalination_zld/work')
from opt import *
from multiprocessing import Pool
DB='[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v7_desalination_zld/work/db.jsonl'
def hybspec(K,taper,bleed,offset,front,mtop):
    lb=[];ub=[]
    if mtop: lb.append(.35);ub.append(1.0)
    if front=='batch': lb.append(.2);ub.append(3.)
    for k in range(K):
        lb.append(.4);ub.append(.96)
        if k==0 or taper:
            lb.append(.02 if k==0 else 0.);ub.append(3.)
            if offset: lb.append(.05);ub.append(1.)
        if bleed and k<K-1: lb.append(0.);ub.append(.9)
    return lb,ub
VARS={ # K,taper,bleed,offset,iso,front,mtop
 'hyb':(3,True,True,True,True,'batch',False),'hybm':(3,True,True,True,True,'batch',True),
 'hyb2':(2,True,True,True,True,'batch',False),'hyb4':(4,True,True,True,True,'batch',False),
 'nobleed':(3,True,False,True,True,'batch',False),'notaper':(3,False,False,True,True,'batch',False),
 'nooffset':(3,True,True,False,True,'batch',False),'noiso':(3,True,True,True,False,'batch',False),
 'crofront':(3,True,True,True,True,'ro',False),'plain':(1,False,False,False,True,'batch',False)}
def start(v):
    K,ta,bl,of,iso,fr,mt=v; x=[]
    if mt:x.append(1.0)
    if fr=='batch':x.append(1.)
    r=(1.3/4.69)**(1/K)
    for k in range(K):
        x.append(r)
        if k==0 or ta:
            x.append(.8 if k==0 else .05)
            if of:x.append(.8)
        if bl and k<K-1:x.append(.2)
    return x
def run(a):
    nm,cap,phk,x0s,ro,fev,seed=a; ph=Phys(**phk); t=time.time()
    kw=dict(rounds=ro,maxfev=fev,seed=seed)
    if nm=='ro': o=optimise('ro_mvr',dec_ro,x0s+[[1.2]],[0.7],[1.7],ph,cap,**{**kw,'rand':10}); ar='ro_mvr'
    elif nm=='bat': o=optimise('batch_mvr',dec_batch,x0s+[[1.3,1.0]],[0.7,0.15],[1.7,3.0],ph,cap,**{**kw,'rand':10}); ar='batch_mvr'
    elif nm[:3]=='cas':
        N=int(nm[3:]); ar='cascade'
        o=optimise(ar,mk_casc(N),x0s+[[s]+[(b/4.69)**(1/N)]*N for s in (.4,.55,.7) for b in (1.3,1.55)],[0.05]+[0.4]*N,[0.9]+[0.98]*N,ph,cap,**{**kw,'rand':200})
    else:
        v=VARS[nm]; ar='hybrid'; K,ta,bl,of,iso,fr,mt=v; lb,ub=hybspec(K,ta,bl,of,fr,mt)
        o=optimise(ar,mk_hyb(K,ta,bl,of,iso,fr,mt),x0s+[start(v)],lb,ub,ph,cap,**{**kw,'rand':300})
    if o is None: return nm,cap,phk,None,time.time()-t
    r=o['r']
    return nm,cap,phk,dict(arch=ar,x=o['x'],design=o['design'],SEC=o['SEC'],area=o['area'],f=o['f'],heat=r['heat_exchanger_area'],mvr=r['mvr_share'],eta=r['eta_II']),time.time()-t
def go(jobs,nproc=8,tmax=100):
    t=time.time(); out=[]
    p=Pool(nproc)
    its=[p.apply_async(run,(j,)) for j in jobs]
    with open(DB,'a') as fh:
        for h in its:
            try: nm,cap,phk,o,dt=h.get(max(0.1,tmax-(time.time()-t)))
            except Exception as e: print('timeout/err',type(e).__name__); continue
            if o is None: print(nm,cap,phk,'infeasible',round(dt,1)); continue
            fh.write(json.dumps(dict(nm=nm,cap=cap,ph=phk,**o))+'\n')
            print('%-9s cap %-4g %s SEC %.4f f %.4f area %.2f heat %.2f mvr %.3f eta %.3f [%.0fs] x=%s'%(nm,cap,phk,o['SEC'],o['f'],o['area'],o['heat'],o['mvr'],o['eta'],dt,[round(v,3) for v in o['x']]),flush=True); out.append(o)
    p.terminate()
    return out
def best(nm=None,cap=None,ph=None):
    b=None
    for l in open(DB):
        d=json.loads(l)
        if (nm is None or d['nm']==nm) and (cap is None or d['cap']==cap) and (ph is None or d['ph']==ph):
            if b is None or d['f']<b['f']: b=d
    return b
