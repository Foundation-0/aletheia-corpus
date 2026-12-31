from pol import *
def bandb2(P,root,T,tolV=1.5e-7,certs=None,stack=None,its=(200,500),verbose=60,wt=None):
    pl=Pol(P);certs=list(certs or []);leaves=[];t0=time.time();tl=t0;ns=0;vol=0;V0=np.prod(np.array(root[1])-root[0])
    if wt is not None:P.wt=wt
    ks=("V","c","g","w");arr={k:np.array([c[k] for c in certs]) for k in ks} if certs else None
    stack=stack or [(np.array(root[0]),np.array(root[1]),None)];mind=1
    while stack and time.time()-t0<T:
        lo,hi,par=stack.pop();r=(hi-lo)/2;c=(hi+lo)/2
        if arr is not None:
            v,m=boxmin(arr,lo,hi);j=int(np.argmax(v))
            if v[j]>=tolV:leaves.append((lo,hi,j));vol+=np.prod(hi-lo)/V0;continue
        R=P.solve(lo,hi);ns+=1;ok=False;yp=c
        if R is not None:
            C=P.clean(R[0]);yp=P.yp
            if np.isfinite(C["V"]):
                b0=lambda C:boxmin({k:np.asarray(C[k])[None] for k in ks},lo,hi)[0][0]
                best=b0(C);val=R[1]-P.Om
                for it in its:
                    if best>=tolV or (val<-2e-5 and "olved" in R[2]):break
                    try:D,vv,n=pl.run(C,r,it)
                    except Exception:break
                    if np.isfinite(D["V"]):
                        b=b0(D)
                        if b>best:best=b;C=D
                    if best<-4e-5:break
                certs.append(C);one={k:np.asarray(C[k])[None] for k in ks}
                arr=one if arr is None else {k:np.concatenate([arr[k],one[k]]) for k in ks}
                if best>=tolV:leaves.append((lo,hi,len(certs)-1));vol+=np.prod(hi-lo)/V0;ok=True
        if ok:continue
        y=np.clip(yp,lo+.1*(hi-lo),hi-.1*(hi-lo));sc=P.wt*(hi-y)*(y-lo);d=int(np.argmax(sc));mid=c[d]
        mind=min(mind,hi[d]-lo[d])
        if hi[d]-lo[d]<1.5e-3:print("STUCK",np.round(lo,4),np.round(hi,4),R[1:] if R else None,best,flush=True);return dict(fail=1,leaves=leaves,certs=certs,stack=stack+[(lo,hi,None)],ns=ns,vol=vol)
        l2=lo.copy();l2[d]=mid;h1=hi.copy();h1[d]=mid;ch=[(lo,h1,0),(l2,hi,0)]
        if yp[d]>mid:ch=ch[::-1]
        stack+=ch[::-1]   # dive to the hard child first
        if verbose and time.time()-tl>verbose:
            tl=time.time();print(ns,"certs",len(certs),"leaves",len(leaves),"stack",len(stack),"mind",mind,"vol %.5f"%vol,round(tl-t0),flush=True)
    return dict(fail=0,leaves=leaves,certs=certs,stack=stack,ns=ns,vol=vol,time=time.time()-t0)
if __name__=="__main__":
    Om=float(sys.argv[1]);S=[int(z) for z in sys.argv[2].split(",")];T=float(sys.argv[3]);K=int(sys.argv[4])
    fr=sorted(set(list(range(1,K+1))+S));P=Prob(fr,S,120,600,Om)
    lo=[0.]+[0.,-.6367]+[-.6367]*(2*len(S)-2);hi=[.5]+[.6367]*(2*len(S))
    wt=np.array([6.,2.7,2.7]+[float(z) for z in (sys.argv[5].split(",") if len(sys.argv)>5 else [])]*2) if len(S)>1 else None
    if len(S)>1:
        w2=[float(z) for z in sys.argv[5].split(",")];wt=np.array([6.,2.7,2.7]+[x for z in w2 for x in(z,z)])
    r=bandb2(P,(lo,hi),T,wt=wt,verbose=15)
    print("Om",Om,S,"FAIL" if r["fail"] else "done" if not r["stack"] else "INCOMPLETE","solves",r["ns"],"certs",len(r["certs"]),"leaves",len(r["leaves"]),"stack",len(r["stack"]),"vol",r["vol"],round(r.get("time",0),1))
    pickle.dump(dict(Om=Om,S=S,fr=fr,root=(lo,hi),**r),open("b2_%s_%s.pkl"%(sys.argv[1],"_".join(map(str,S))),"wb"))
