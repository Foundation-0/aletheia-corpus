"""Independent stdlib solver of the full clock-wall Einstein-Maxwell system from the K=0 slice of Kerr-Newman.
Unknowns: Killing Gram matrix H (z,phi), trace-free mixed extrinsic curvature s^a_b, density mu, potentials A_a, momenta P^a."""
import math,sys,time
from asym import Grid,cmc,mv,solve,closed
def initial(g,a,Q):
    m=g.m; r0=(3+math.sqrt(9-8*(a*a+Q*Q)))/4
    R,V,_=cmc(g,a,Q,0.,[r0-.05*a*a*math.sqrt(1-a*a-Q*Q)]*m); dR=mv(g.De,R)
    P=closed(a,Q); Om=a/(P['rho']**2+a*a)
    Y=[[0.]*m for _ in range(12)]
    for i in range(m):
        r,c,q,dr=R[i],g.c[i],g.q[i],dR[i]; S=r*r+a*a*c*c; D=2*r-r*r-a*a-Q*Q; F=2*r-Q*Q
        rt=math.sqrt(S*(D-q*dr*dr)); nr=-D/rt; nq=-dr/rt          # n^c = q*nq
        Sr,Sc=2*r,2*a*a*c; dS=nr*Sr+q*nq*Sc; dF=2*nr; dq=-2*c*nq   # dq: n(q)/q
        z=F/S-1; h=-a*F/S; f=r*r+a*a+a*a*q*F/S; dfs=dF/S-F*dS/S**2
        kz=dfs/2; kh=(-a*dfs+h*dq)/2; kf=(2*r*nr+a*a*q*(dfs+dq*F/S)+f*dq)/2
        # rotate: phi = phi' + Om z
        A_z=-Q*r/S; A_f=Q*a*r/S; dg=nr/S-r*dS/S**2; dAz=-Q*dg; dAf=Q*a*(dg+dq*r/S)
        kz,kh=kz+2*Om*q*kh+Om*Om*q*kf,kh+Om*kf; z,h=z+2*Om*q*h+Om*Om*q*f,h+Om*f
        A_z+=Om*q*A_f; dAz+=Om*q*dAf
        det=z*f-q*h*h
        Y[0][i],Y[1][i],Y[2][i]=z,q*h,q*f
        Y[3][i]=(f*kz-q*h*kh)/det; Y[4][i]=q*(f*kh-h*kf)/det; Y[5][i]=(-h*kz+z*kh)/det; Y[6][i]=(-q*h*kh+z*kf)/det
        Y[7][i]=rt; Y[8][i]=A_z; Y[9][i]=q*A_f
        Y[10][i]=rt*(f*dAz-q*h*dAf)/det; Y[11][i]=rt*(-h*dAz+z*dAf)/det
    return Y
class Flow:
    def __init__(s,g,a,Q,Ec): s.g,s.a,s.Q,s.Ec,s.w=g,a,Q,Ec,(math.sqrt(2/(3*Ec)) if Ec else 0.); s.em=Q!=0; s.n=0
    def EK(s,p):
        if not s.Ec: return 2*p*p/3,-p
        t=math.sin(s.w*p); return s.Ec*t*t,-math.sin(2*s.w*p)/(2*s.w)
    def rhs(s,p,Y):
        g=s.g; m=g.m; De,Do=g.De,g.Do; E,K=s.EK(p); s.n+=1; rm=range(m)
        z,h,f,s1,s2,s3,s4,mu=Y[:8]
        det=[u*v-t*t for u,v,t in zip(z,f,h)]
        ss=[u*u+v*v+2*b*e+(u+v)**2 for u,v,b,e in zip(s1,s4,s2,s3)]
        dz,dh,df=mv(De,z),mv(De,h),mv(De,f)
        if s.em:
            Az,Af=mv(De,Y[8]),mv(De,Y[9]); pz,pf=Y[10],Y[11]
            im=[1/(u*u) for u in mu]
            uz=[z[i]*pz[i]+h[i]*pf[i] for i in rm]; uf=[h[i]*pz[i]+f[i]*pf[i] for i in rm]   # H P
            wz=[f[i]*Az[i]-h[i]*Af[i] for i in rm]; wf=[z[i]*Af[i]-h[i]*Az[i] for i in rm]   # adj(H) A'
            e2=[(pz[i]*uz[i]+pf[i]*uf[i])*im[i] for i in rm]; b2=[(Az[i]*wz[i]+Af[i]*wf[i])*im[i] for i in rm]
        else: e2=b2=[0.]*m
        co=[u/v for u,v in zip(det,mu)]
        M=[]
        for i in rm:
            r=[0.]*m; di=Do[i]
            for k in rm:
                t=-di[k]*co[k]
                r=[x+t*y for x,y in zip(r,De[k])]
            r[i]+=mu[i]*(ss[i]+E/2+e2[i]+b2[i]); r.append(mu[i]); M.append(r)
        # elimination without pivoting (positive operator)
        for i in rm:
            Mi=M[i]; iv=1/Mi[i]; tail=Mi[i+1:]
            for k in range(i+1,m):
                Mk=M[k]; t=Mk[i]*iv
                Mk[i+1:]=[x-t*y for x,y in zip(Mk[i+1:],tail)]
        N=[0.]*m
        for i in range(m-1,-1,-1):
            Mi=M[i]; N[i]=(Mi[m]-sum([Mi[j]*N[j] for j in range(i+1,m)]))/Mi[i]
        nm=[u/v for u,v in zip(N,mu)]
        c1=mv(Do,[nm[i]*(f[i]*dz[i]-h[i]*dh[i]) for i in rm]); c2=mv(Do,[nm[i]*(f[i]*dh[i]-h[i]*df[i]) for i in rm])
        c3=mv(Do,[nm[i]*(z[i]*dh[i]-h[i]*dz[i]) for i in rm]); c4=mv(Do,[nm[i]*(z[i]*df[i]-h[i]*dh[i]) for i in rm])
        out=[[0.]*m for _ in range(12)]; k3=K/3
        for i in rm:
            n2=2*N[i]; a1,a2,a3,a4=s1[i]+k3,s2[i],s3[i],s4[i]+k3
            out[0][i]=n2*(z[i]*a1+h[i]*a3); out[1][i]=n2*(z[i]*a2+h[i]*a4); out[2][i]=n2*(h[i]*a2+f[i]*a4)
            kn=-K*N[i]; t=1/3-E*N[i]/2; q=.5/mu[i]
            x1=x2=x3=x4=0.
            if s.em:
                t+=N[i]*(e2[i]-b2[i]); v=2*N[i]*im[i]
                x1=v*(-pz[i]*uz[i]+wz[i]*Az[i]); x2=v*(-pz[i]*uf[i]+wz[i]*Af[i]); x3=v*(-pf[i]*uz[i]+wf[i]*Az[i]); x4=v*(-pf[i]*uf[i]+wf[i]*Af[i])
                out[8][i]=nm[i]*uz[i]; out[9][i]=nm[i]*uf[i]
            out[3][i]=kn*s1[i]+q*c1[i]+t+x1; out[4][i]=kn*s2[i]+q*c2[i]+x2; out[5][i]=kn*s3[i]+q*c3[i]+x3; out[6][i]=kn*s4[i]+q*c4[i]+t+x4
            out[7][i]=-kn*mu[i]
        if s.em: out[10]=mv(Do,[nm[i]*wz[i] for i in rm]); out[11]=mv(Do,[nm[i]*wf[i] for i in rm])
        return out
    def area(s,Y):
        return math.fsum(w*mu*math.sqrt(f/(z*f-h*h)) for w,mu,z,h,f in zip(s.g.w,Y[7],Y[0],Y[1],Y[2]))
    def spin(s,Y): return math.fsum(w*mu*b for w,mu,b in zip(s.g.w,Y[7],Y[4]))/2
    def ham(s,p,Y):
        g=s.g; z,h,f=Y[:3]; mu=Y[7]; E,K=s.EK(p); De=g.De; det=[u*v-t*t for u,v,t in zip(z,f,h)]
        d1=mv(De,det); dd=mv(g.Do,d1); dm=mv(De,mu); dz,dh,df=mv(De,z),mv(De,h),mv(De,f); Az,Af=mv(De,Y[8]),mv(De,Y[9]); w=0
        for i in range(g.m):
            R=-(dd[i]-d1[i]*dm[i]/mu[i]-(dz[i]*df[i]-dh[i]**2)/2)/mu[i]**2
            u,v,b,e=Y[3][i],Y[6][i],Y[4][i],Y[5][i]; ss=u*u+v*v+2*b*e+(u+v)**2; pz,pf=Y[10][i],Y[11][i]
            em=(pz*(z[i]*pz+h[i]*pf)+pf*(h[i]*pz+f[i]*pf)+Az[i]*(f[i]*Az[i]-h[i]*Af[i])+Af[i]*(z[i]*Af[i]-h[i]*Az[i]))/mu[i]**2
            w=max(w,abs(R+E-ss-2*em)/(abs(R)+E+ss+2*em))
        return w
SEQ=(2,4,6,8,10,12,14)
def gbs(F,z,Y,H):
    """one extrapolated midpoint step in z, phi=sinh z"""
    def f(z,Y):
        c=math.cosh(z); return [[c*v for v in r] for r in F.rhs(math.sinh(z),Y)]
    lin=lambda A,h,B:[[u+h*v for u,v in zip(p,q)] for p,q in zip(A,B)]
    f0=f(z,Y); T=[]
    for j,n in enumerate(SEQ):
        h=H/n; a,b=Y,lin(Y,h,f0)
        for k in range(1,n): a,b=b,lin(a,2*h,f(z+k*h,b))
        e=f(z+H,b); row=[[[.5*(u+v+h*w) for u,v,w in zip(p,q,r)] for p,q,r in zip(a,b,e)]]
        for k in range(1,j+1):
            r=1/((n/SEQ[j-k])**2-1)
            row.append([[u+(u-v)*r for u,v in zip(p,q)] for p,q in zip(row[k-1],T[k-1])])
        T=row; 
        if j==len(SEQ)-1:
            err=0.
            for p,q,y in zip(T[j],T[j-1],Y):
                sc=max(max(map(abs,p)),max(map(abs,y)))
                if sc>0: err=max(err,max(abs(u-v) for u,v in zip(p,q))/sc)
    return T[-1],err
def bounce(a,Q,Ec,m,k,tol=1e-11):
    """ln(A_min/A_-) of the first bounce, from the full equations."""
    P=closed(a,Q); g=Grid(m,k); F=Flow(g,a,Q,Ec); Y=initial(g,a,Q); A0=P['rho']**2+a*a
    L=lambda Y: math.log(F.area(Y)/A0)
    z,H=0.,.02; ham0=F.ham(0.,Y); past=[(z,Y,L(Y))]; J0=F.spin(Y)
    def advance(z,Y,H,stop):
        while True:
            h=min(H,stop-z); Y1,err=gbs(F,z,Y,h)
            if err>tol and h>.004: H=h*max(.3,.8*(tol/err)**(1/13)); continue
            return z+h,Y1,max(H,min(.2,h*min(2.,max(.5,.85*(tol/max(err,1e-16))**(1/13)))))
    while True:
        z,Y,H=advance(z,Y,H,1e9); past=past[-60:]+[(z,Y,L(Y))]
        if len(past)>3 and past[-1][2]>past[-2][2] and past[-1][2]>past[-3][2]: break
    (x0,_,y0),(x1,_,y1),(x2,_,y2)=past[-3:]
    zs=x1-.5*((x1-x0)**2*(y1-y2)-(x1-x2)**2*(y1-y0))/((x1-x0)*(y1-y2)-(x1-x2)*(y1-y0))
    for rep in range(4):
        half=.12; pts=[zs+half*t for t in(-1,-2/3,-1/3,0,1/3,2/3,1)]
        z,Y,_=[p for p in past if p[0]<=pts[0]+1e-12][-1]; hist=[]
        for p in pts:
            while z<p-1e-12: z,Y,_=advance(z,Y,p-z,p)
            hist.append(L(Y))
        ts=[-1,-2/3,-1/3,0,1/3,2/3,1]; b=hist[3]; co=solve([[t**j for j in range(7)] for t in ts],[v-b for v in hist]); t=0.
        for _ in range(50): t-=max(-3.,min(3.,sum(j*co[j]*t**(j-1) for j in range(1,7))/sum(j*(j-1)*co[j]*t**(j-2) for j in range(2,7))))
        zs+=half*t
        if abs(t)<.7: break
    u=b+sum(c*t**j for j,c in enumerate(co)); e=math.sqrt(abs(P['c1'])/Ec)
    return dict(a=a,Q=Q,Ec=Ec,X=Ec/P['c1'],m=m,k=k,tol=tol,A=A0*math.exp(u),lnA=u,ratio=u/(2/3*e),kappa=(u/(2/3*e)-1)/e,phi=math.sinh(zs),dJ=F.spin(Y)/J0-1,ham=F.ham(math.sinh(z),Y),n=F.n)
if __name__=="__main__":
    import json
    a,Q=map(float,sys.argv[1:3]); X=sys.argv[3]; m=int(sys.argv[4]); k=float(sys.argv[5]); tol=float(sys.argv[6]) if len(sys.argv)>6 else 1e-11
    Ec=float(X[1:]) if X[0]=="E" else float(X)*closed(a,Q)['c1']
    t=time.time(); r=bounce(a,Q,Ec,m,k,tol); r['sec']=round(time.time()-t,1); print(json.dumps(r),flush=True)
