"""Adaptive-coordinate B&B: S large; split coordinate by reversed-constraint violation. parallel by static frontier."""
from bb2 import *
np.seterr(all="ignore")
def solve_node(P,pl,lo,hi,arr,its,tolV):
    ks=("V","c","g","w");r=(hi-lo)/2;c=(hi+lo)/2
    R=P.solve(lo,hi)
    if R is None:return None,-1,c,None
    C=P.clean(R[0]);yp=P.yp;viol=P.viol
    if not np.isfinite(C["V"]) or (C["V"]<-2e-3 and hi[1]-lo[1]<.1):
        R=P.alt.solve(lo,hi) if getattr(P,"alt",None) else None
        if R is None:return None,-1,yp,viol
        C=P.clean(R[0]);yp=P.alt.yp;viol=P.alt.viol
        if not np.isfinite(C["V"]):return None,-1,yp,viol
    b0=lambda C:boxmin({k:np.asarray(C[k])[None] for k in ks},lo,hi)[0][0]
    best=b0(C);val=R[1]-P.Om
    for it in its:
        if best>=tolV or (val<-4e-5 and "olved" in R[2]):break
        try:D,vv,n=pl.run(C,r,it)
        except Exception:break
        if np.isfinite(D["V"]):
            b=b0(D);gain=b-best
            if b>best:best=b;C=D
        if best<(-2.5e-5 if it<1000 else -5e-6):break
    return C,best,yp,viol
class P3(Prob):
    def solve(s,lo,hi):
        R=Prob.solve(s,lo,hi)
        if R is not None:
            x=s.lastx;F=x[:s.nf];M=x[s.nf:-1]
            a=s.al@F;b=s.be@F;A=s.Am@M;v=s.s*a-A-a*a-b*b
            s.viol=np.array([max(v[s.ix[m]],0) for m in s.S])
        return R
def run(P,stack,T,V0,tolV=1.5e-7,its=(200,500),verbose=30,seed=None,capw=8e-4,name=""):
    pl=Pol(P);ks=("V","c","g","w");certs=list(seed or []);arr={k:np.array([c[k] for c in certs]) for k in ks} if certs else None
    leaves=[];t0=time.time();tl=t0;ns=0;vol=0.;fail=[];mdep=0;splits={}
    base=np.array([6.]+[1.]*(P.nd-1))
    while stack and time.time()-t0<T:
        lo,hi,dep=stack.pop();mdep=max(mdep,dep)
        if arr is not None:
            v,m=boxmin(arr,lo,hi);j=int(np.argmax(v))
            if v[j]>=tolV:leaves.append((lo,hi,j));vol+=np.prod((hi-lo)/V0);continue
        C,best,y,viol=solve_node(P,pl,lo,hi,arr,its,tolV);ns+=1
        if C is not None and best>-3e-3:
            certs.append(C);one={k:np.asarray(C[k])[None] for k in ks};arr=one if arr is None else {k:np.concatenate([arr[k],one[k]]) for k in ks}
            if best>=tolV:leaves.append((lo,hi,len(certs)-1));vol+=np.prod((hi-lo)/V0);continue
        y=np.clip(y,lo+.05*(hi-lo),hi-.05*(hi-lo));gap=(hi-y)*(y-lo);sc=np.zeros(P.nd)
        low=P.lw*gap[:3]
        needhigh=False
        if len(P.S)>1 and low.max()<P.lowthr:
            needhigh=True
        elif len(P.S)>1 and low.max()<P.lowtest:
            l3=lo.copy();h3=hi.copy();l3[:3]=y[:3]-2e-4;h3[:3]=y[:3]+2e-4
            R3=P.solve(l3,h3)
            if R3 is not None and R3[1]<P.Om+P.bias:
                needhigh=True;viol=P.viol;yy=P.yp;y[3:]=np.clip(yy[3:],lo[3:]+.05*(hi-lo)[3:],hi[3:]-.05*(hi-lo)[3:]);gap=(hi-y)*(y-lo)
        if needhigh:
            for j,m in enumerate(P.S):
                if j==0:continue
                u=P.wm[j]*min(viol[j],gap[1+2*j]+gap[2+2*j]);k=1+2*j+int(gap[2+2*j]>gap[1+2*j]);sc[k]=u
            if sc.max()<=1e-9:sc[:3]=low
        else:sc[:3]=low
        d=int(np.argmax(sc))
        if hi[d]-lo[d]<capw:
            fail.append((lo,hi,best));print(name,"STUCK",best,d,len(fail),flush=True)
            if len(fail)>=3:break
            continue
        splits[d]=splits.get(d,0)+1;mid=(lo[d]+hi[d])/2;l2=lo.copy();l2[d]=mid;h1=hi.copy();h1[d]=mid;ch=[(lo,h1,dep+1),(l2,hi,dep+1)]
        if y[d]<mid:ch=ch[::-1]
        stack+=ch
        if verbose and time.time()-tl>verbose:
            tl=time.time();print(name,ns,"certs",len(certs),"leaves",len(leaves),"stack",len(stack),"mdep",mdep,"vol %.6f"%vol,round(tl-t0),"splits",{str(P.dims[k]):v for k,v in splits.items()},flush=True)
    return dict(leaves=leaves,certs=certs,stack=stack,ns=ns,vol=vol,fail=fail,time=time.time()-t0)
def make(Om,S,K,nf=120,nM=600,rk=.7,wm=None):
    fr=sorted(set(list(range(1,K+1))+S));P=P3(fr,S,nf,nM,Om)
    P.wm=np.array(wm or [2.7]+[.5]*(len(S)-1));P.tw=np.array([.02]+[.1]*(len(S)-1));P.rk=rk;P.lw=np.array([6.,2.7,2.7]);P.lowthr=3e-6;P.lowtest=1e-3;P.bias=2e-5
    lo=[0.];hi=[.5]
    for m in S:
        sh=P.s[P.ix[m]]/2;lo+=[sh-.6367,-.6367];hi+=[sh+.6367,.6367]
    lo[1]=0.
    return P,np.array(lo),np.array(hi)
if __name__=="__main__":
    Om=float(sys.argv[1]);S=[int(z) for z in sys.argv[2].split(",")];T=float(sys.argv[3]);K=int(sys.argv[4]);nm=sys.argv[5]
    P,lo,hi=make(Om,S,K)
    r=run(P,[(lo,hi,0)],T,hi-lo,name=nm)
    print(nm,"Om",Om,S,"FAIL" if r["fail"] else "done" if not r["stack"] else "INCOMPLETE","solves",r["ns"],"certs",len(r["certs"]),"leaves",len(r["leaves"]),"stack",len(r["stack"]),"vol",r["vol"],round(r["time"],1))
    pickle.dump(dict(Om=Om,S=S,fr=P.fr,root=(lo,hi),**r),open("b3_%s.pkl"%nm,"wb"))
