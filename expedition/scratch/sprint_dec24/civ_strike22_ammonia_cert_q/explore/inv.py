import sys,time;sys.path.insert(0,'../deliverable');sys.path.insert(0,'../explore');sys.dont_write_bytecode=True
from ammonia_engine import *
import m;m.U1,m.U2=.024,.036
from multiprocessing import Pool
def st(ctl,p):
    M=m.Mod(S=2.,a=float(p['a'][0]+p['a'][1])/2,i=float(sum(p['i']))/2,phi=float(sum(p['phi']))/2)
    k=dict(b=float(ctl['b'])) if 'b' in ctl else dict(Tset=float(ctl['Tset']))
    x,_=M.run([480,450,140],lambda t:(float(ctl['L']),float(ctl['m']),float(ctl['q']),k),400,h=.2)
    return x
def job(z):
    ctl,p,tag=z
    t0=time.time();x=st(ctl,p)
    try: B=find_invariant(Field(ctl,p),[(int(v*TS),int(v*TS)) for v in x])
    except Exception as e: B=None;tag+=repr(e)
    return tag,[round(v) for v in x],B and [(round(a/TS,1),round(b/TS,1)) for a,b in B],round(time.time()-t0,1)
R=lambda *v:tuple(Fr(str(u)) for u in v)
def P(a,i,f):return dict(a=R(*a),i=R(*i),phi=R(*f))
jobs=[]
F_=lambda *v:[Fr(str(u)) for u in v]
for n,p in (('pt',P((1,1),(.08,.08),(1,1))),('pt.6',P((.6,.6),(.08,.08),(1,1))),('cell',P((.6,.65),(.1,.11),(.95,.96))),('cellhi',P((.95,1),(.05,.06),(.99,1))),('big',P((.6,.7),(.09,.11),(.95,.975)))):
  for L,mm,q,b in ((1,1,.25,.08),(.6,.6,.25,.08),(1,1,.25,.13)):
    L,mm,q,b=F_(L,mm,q,b);jobs.append((dict(L=L,m=mm,q=q,b=b),p,f'{n} fix {float(L)} {float(b)}'))
  for L,mm,q in ((1,1,.2),(1,1,.25),(.6,.6,.2),(.2,.2,0),(.2,.2,.05),(.2,.24,0),(.15,.15,0),(.15,.18,0)):
    L,mm,q=F_(L,mm,q);jobs.append((dict(L=L,m=mm,q=q,Tset=Fr(375),dT=Fr(1,2)),p,f'{n} tic {float(L)} {float(mm)} {float(q)}'))
if __name__=='__main__':
    with Pool(14) as p:
        for r in p.imap(job,jobs): print(*r)
