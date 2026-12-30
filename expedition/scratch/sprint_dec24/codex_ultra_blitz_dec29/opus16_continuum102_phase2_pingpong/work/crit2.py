from evo import *
def lnarea(I,Y): return math.log((I.B.I['OE']@(np.exp(Y[2]+Y[0]/2)*I.sn*I.Ts))@(1/(2*np.arange(I.n)+1)))
def bounce(a,Q,Ec,n,phis,tol=1e-10):
    I=Interior(n,a,Q,Ec); R=Run(I,tol,remap=False); R.cfl=1.; r=(a*a+Q*Q)/(1+math.sqrt(1-a*a-Q*Q)); A0=math.log(r*r+a*a); w=I.w/math.pi; last=0.
    for it in range(6):
        ts=phis*np.linspace(.88,1.12,7); u=[]
        if ts[0]*w<last: I=Interior(n,a,Q,Ec); R=Run(I,tol,remap=False); R.cfl=1.; last=0.
        for x in ts: R.go('p',last,x*w); last=x*w; u.append(lnarea(I,R.Y)-A0)
        z=(ts/phis-1)/.12; co=np.polyfit(z,u,6); g=np.linspace(-1,1,4001); i=np.argmin(np.polyval(co,g)); 
        z0=g[i]
        for _ in range(20): z0-=np.polyval(np.polyder(co),z0)/np.polyval(np.polyder(co,2),z0) if 0<i<4000 else 0
        new=phis*(1+.12*z0)
        if 0<i<4000 and abs(z0)<.6: return new,np.polyval(co,z0),R,I
        phis=new
    return new,np.polyval(co,z0),R,I
if __name__=="__main__":
    a,Q,c1,c2,Ec,n,tol=[float(x) for x in sys.argv[1:8]]; n=int(n)
    lam=c1*Ec**(1/3)/c2**(2/3); g=np.exp(np.linspace(-1,8,20001)); F=lam/g+1/g**2+g/9
    i=np.argmin(F); y,Fm=g[i],F[i]; ph=math.sqrt(y*(c2*Ec)**(1/3)); t0=time.time(); f,u,R,I=bounce(a,Q,Ec,n,ph,tol); x=diag(I,R.t,R.Y)
    print('a=%.10g Q=%.8g Ec=%g n%d tol%g lam=%.3f phi*=%.4f (pred %.4f) u=%.8e scaled %.5f F(lam)=%.5f ratio %.5f ham %.0e %.0fs'%(a,Q,Ec,n,tol,lam,f,ph,u,u*Ec**(2/3)/c2**(1/3),Fm,u*Ec**(2/3)/c2**(1/3)/Fm,x['ham'],time.time()-t0),flush=True)
