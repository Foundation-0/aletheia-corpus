import m
from m import *
from multiprocessing import Pool
m.U1,m.U2=.024,.036
def job(z):
    if z[0]=='fold':
        _,b,a,phi,i,L=z
        M=Mod(S=2.,a=a,phi=phi,i=i)
        x,_=M.run([480,450,150],lambda t:(L,L,.25,dict(b=b)),400,h=.2)
        return z,[round(v) for v in x]
    if z[0]=='ctl':
        _,a,phi,i,L,rr,q,Ts=z
        M=Mod(S=2.,a=a,phi=phi,i=i)
        x,tr=M.run([480,450,150],lambda t:(L,L*rr,q,dict(Tset=Ts)),400,h=.2)
        return z,[round(v) for v in x],round(M.f(x,L,L*rr,q,Tset=Ts)[1][0]),round(max(r[1] for r in tr)),round(max(r[2] for r in tr))
    if z[0]=='ramp':
        _,mode=z
        M=Mod(S=2.,a=.6,phi=1.,i=.08); b=.13
        x,_=M.run([460,420,150],lambda t:(.6,.6,.25,dict(b=b)),400,h=.1)
        if mode=='fix': c=lambda t:(1.,1.,.25,dict(b=b))
        if mode=='slow': c=lambda t:(min(1,.6+.4*t/120),min(1,.6+.4*t/120),.25,dict(b=b))
        if mode=='quench': c=lambda t:(1.,1.,.40,dict(b=b))
        if mode=='q.7': c=lambda t:(.8,.8,.35,dict(b=b))
        if mode=='tic': c=lambda t:(1.,1.,.25 if t>30 else .1,dict(Tset=375))
        if mode=='tic2': c=lambda t:(1.,1.,.2,dict(Tset=375))
        w,tr=M.run(x,c,200,h=.05)
        return z,[round(v) for v in x],[round(v) for v in w],'T1',round(min(r[1] for r in tr)),round(max(r[1] for r in tr)),'T2',round(min(r[2] for r in tr)),round(max(r[2] for r in tr)),[ (round(r[0]),round(r[1]),round(r[2]),round(r[3])) for r in tr[::100][:14]]
C=[(1,1,.05),(1,1,.11),(.6,.95,.11),(.6,.95,.05),(1,.95,.05),(.6,1,.11)]
J_=[('fold',b,a,p,i,L) for b in (.02,.04,.06,.08) for a,p,i,Ls in ((1,1,.05,(1,)),(.6,1,.11,(1,)),(.6,.95,.11,(.6,.5,.45,.4,.35,.3))) for L in Ls]
J_+=[('ctl',*c,L,rr,q,Ts) for L,rr,q,Ts in ((1,1,.2,375),(.5,1,.2,375),(.25,1,.05,375),(.2,1,.0,375),(.2,1,.05,375),(.2,1.2,.0,375)) for c in C]
J_+=[('ramp',k) for k in ('fix','slow','quench','q.7','tic','tic2')]
if __name__=='__main__':
    with Pool(12) as p:
        for r in p.imap(job,J_): print(*r)
