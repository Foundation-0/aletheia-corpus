from relax import *
import sys,glob
def ccp(S,sym,nf,fr,start,T,tol=2e-8):
    """start: dict m->(al,be), E"""
    t=time.time();al,be,E=start;hist=[]
    while time.time()-t<T:
        r=solve(fr,(E,E),{m:(al[m],al[m]) for m in S},{m:(be[m],be[m]) for m in S},nf,2*nf,sym=sym,concave=S,nobox=True)
        if r["val"] is None or not np.isfinite(r["val"]):break
        hist.append(r["val"]);al={m:r["al"][m] for m in S};be={m:r["be"].get(m,0.) for m in S};E=0. if sym else r["E"]
        if len(hist)>2 and hist[-2]-hist[-1]<tol:break
    return hist,al,be,E,r
def mom(F,S):
    N=len(F);x=np.linspace(-1,1,N+1);al={};be={}
    for m in S:
        xi=np.pi*m/2;al[m]=F@cint(xi,x[:-1],x[1:]);be[m]=F@sint(xi,x[:-1],x[1:])
    return al,be,F@np.diff(x**2)/2
if __name__=="__main__":
    sym=int(sys.argv[1]);nf=int(sys.argv[2]);T=float(sys.argv[3])
    F=np.load(sys.argv[4])
    fr0=list(range(1,33))+[m+.5 for m in range(1,24)]
    for a in sys.argv[5:]:
        S=[float(z) if '.' in z else int(z) for z in a.split(",")];fr=sorted(set(fr0+S))
        st=mom(F,S)
        if st[0][2]<0:F=1-F;st=mom(F,S)
        h,al,be,E,r=ccp(S,sym,nf,fr,st,T)
        print("sym" if sym else "gen",nf,S,"start",round(h[0],6),"->",round(h[-1],6),len(h),{m:round(float(v),4) for m,v in al.items()},{m:round(float(v),4) for m,v in be.items()} if not sym else "",flush=True)
