import sys,time;sys.path.insert(0,'../deliverable');sys.dont_write_bytecode=True
from ammonia_engine import *
from multiprocessing import Pool
Q=lambda s:Fr(str(s))
def P(a,i,f):
    g=lambda v:(Q(v),Q(v)) if not isinstance(v,tuple) else (Q(v[0]),Q(v[1]))
    return dict(a=g(a),i=g(i),phi=g(f))
def C(L,r,q,b=None,T=None,dT='0.5'):
    d=dict(L=Q(L),m=Q(L)*Q(r),q=Q(q))
    if b is not None:d['b']=Q(b)
    else:d['Tset']=Q(T);d['dT']=Q(dT)
    return d
sh=lambda B:[(round(a/TS,1),round(b/TS,1)) for a,b in B]
dead=lambda B:B[0][1]<200*TS and B[1][1]<200*TS
def job(z):
    t0=time.time();tag=z[1]
    try:
        if z[0]=='trans':       # steady at c0, then controls c1
            _,_,p,c0,seed,c1,T,mode=z
            F=Field(c0,p);x=newton(F,seed);A=jac_inv(F,x)
            mir=[(r,miranda(F,x,A,[r,r,r],4)) for r in (256,512)]
            box=[(v-64,v+64) for v in x]
            stop=dead
            if mode=='rec':
                Bf=find_invariant(Field(c1,p),[(v,v) for v in newton(Field(c1,p),(496,466,140))]);stop=lambda B:inside(B,Bf)
            hs,n,ok=tube(Field(c1,p),box,Fr(T),stop)
            return tag,[round(v/TS,1) for v in x],mir,'steps',len(hs),'t',float(sum(hs)),ok,sh(n[-1]),'maxT1',round(max(b[0][1] for b in n)/TS,1),round(time.time()-t0,1)
        if z[0]=='cell':
            _,_,p,cf,cl=z
            mid=lambda p:{k:((v[0]+v[1])/2,)*2 for k,v in p.items()}
            xf=newton(Field(cf,mid(p)),(496,466,150)); Bf=find_invariant(Field(cf,p),[(v,v) for v in xf])
            Bl=find_invariant(Field(cl,p),[(500*TS,500*TS),(462*TS,462*TS),(195*TS,195*TS)])
            r=[tag,Bf and sh(Bf),Bl and sh(Bl)]
            if Bf and Bl:
                for a,c,b in ((Bf,cl,Bl),(Bl,cf,Bf)):
                    hs,n,ok=tube(Field(c,p),a,Fr(400),lambda B:inside(B,b))
                    r+=[ok,len(hs),float(sum(hs)),round(max(x[0][1] for x in n)/TS,1),round(min(min(x[0][0],x[1][0]) for x in n)/TS,1)]
            return (*r,round(time.time()-t0,1))
    except Exception as e: return tag,'ERR',repr(e),round(time.time()-t0,1)
J=[]
for i in ('.08','.095','.11'):
    p=P('.6',i,1);c0=C('.6',1,'.25','.13')
    s=(462,411,140) if i=='.08' else (445,375,175)
    J+=[('trans',f'fix {i}',p,c0,s,C(1,1,'.25','.13'),200,'d'),('trans',f'quench {i}',p,c0,s,C(1,1,'.4','.13'),200,'d'),('trans',f'coord {i}',p,c0,s,C(1,1,'.2',None,375),300,'rec')]
p=P('.6','.11','.95')
for L in ('.5','.55','.57'): J.append(('trans',f'base {L}',p,C(1,1,'.25','.08'),(472,428,152),C(L,1,'.25','.08'),900,'d'))
for r,T in (('.65',395),('.7',395)):
  for n,a,i in (('A',('.6','.7'),('.1','.11')),('B',('.6','.7'),('.05','.06')),('C',('.9','1'),('.05','.06')),('D',('.9','1'),('.1','.11'))):
    J.append(('cell',f'{n} {r}',P(a,i,('.95','.975')),C(1,1,'.2',None,375),C('.2',r,0,None,T)))
if __name__=='__main__':
    with Pool(15) as q:
        for r in q.imap(job,J): print(*r,flush=True)
