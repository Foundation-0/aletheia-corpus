"""one configuration: r1.py tag mu key=expr ...   keys: P Q (S=1/2, S=3/2 positivity) G GQ (ground-state) ZP ZG (raw spec lists)"""
import sys,os,time
from prob import *;from fam import *
D=disk;tag=sys.argv[1];mu=float(sys.argv[2]);kv=dict(a.split('=',1) for a in sys.argv[3:])
f1=lambda a,b,c:len({a,b,c})<3 and mst(a,b,c)<=2
coin=lambda a,b,c:len({a,b,c})<3 and mst(a,b,c)<=1
star1=lambda a,b,c:len({a,b,c})==1 or (len({a,b,c})==2 and mst(a,b,c)<=1 and O in(a,b,c))
tot=lambda k:(lambda a,b,c:min(sum(d1(x,o) for x in(a,b,c)) for o in (O,))<=k)
def win(R0=0,R={},T=-1,T2=None):
    # window by type: on-site strings R0, two-site strings with squared separation d in R[d], three-site strings (connected L/straight) T
    def f(a,b,c):
        s={a,b,c};w=max(x*x+y*y for x,y in s)
        if len(s)==1: return w<=R0
        if len(s)==2: p,q=s;return w<=R.get(e2(p,q),-1)
        return mst(a,b,c)<=2 and w<=T and (T2 is None or T2(a,b,c))
    return f
def HQ(R1,R0,R={},*a,**k): return H1(D(R1))+[half([x],[x],x) for x in D(R0)]+H3(D(max([1]+list(R.values())+list(a[:1]))),win(-1,R,*a,**k))
def QQ(*a,**k): return Q3(D(18),win(*a,**k))
def B5(W,p=(2,3)): return [x for b in bonds(W) for q in p for x in cl_half(b,q)]
def P5(prs_,p=(2,)): return [x for b in prs_ for q in p for x in cl_half(b,q)]
def pr(W,dd): return [(a,b) for a,b in it.combinations(W,2) if e2(a,b)==dd]
def thru(dd,R=9): return [q for q in pr(D(R),dd) if O in q]
def B5q(W,p=(2,3)): return [x for b in bonds(W) for q in p for x in cl_q(b,q)]
spec=[]
for k,lab,kind in (('P','h','P'),('Q','q','P'),('G','Gh','G'),('GQ','Gq','G')):
    if k in kv: spec+=both(lab,kind,eval(kv[k]))
for k in('ZP','ZG'):
    if k in kv: spec+=eval(kv[k])
if __name__=='__main__':
    t=time.time();prepare(tag,spec,maxeom=int(os.environ.get('EOM','99')));p=load(tag,mu);g=any(s[1]=='G' for s in spec)
    P_,D_,rc,X,y=ipm_c(p,None if g else 7/8,tol=float(os.environ.get('TOL','3e-5')),tlim=float(os.environ.get('CAP','80')),nth=int(os.environ.get('TH','5')))
    import pickle;pickle.dump(dict(X=X,y=y,P=P_,D=D_,rc=rc,mu=mu,args=sys.argv[1:]),open(TMP+'/'+tag+'.sol','wb'))
    print('RESULT',tag,'mu',mu if g else 'free','bound P %.6f D %.6f'%(P_,D_),'rc',rc,'dens %.4f'%(2*y[p.kn]),'t %.0f'%(time.time()-t),' '.join(sys.argv[3:]),flush=True)
