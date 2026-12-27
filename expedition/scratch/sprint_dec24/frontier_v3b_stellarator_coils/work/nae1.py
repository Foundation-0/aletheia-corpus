import numpy as np
from numpy import pi, cos, sin
def fdiff(n, L=2*pi):
    k=np.fft.fftfreq(n,1/n); k[n//2]=0 if n%2==0 else k[n//2]
    return np.real(np.fft.ifft(1j*k[:,None]*np.fft.fft(np.eye(n),axis=0),axis=0))*2*pi/L
def axis(rc,zs,nfp,n=61):
    ph=2*pi*np.arange(n)/n/nfp; k=nfp*np.arange(len(rc)); 
    R=[cos(np.outer(ph,k))@rc, -sin(np.outer(ph,k))@(k*rc), -cos(np.outer(ph,k))@(k**2*rc), sin(np.outer(ph,k))@(k**3*rc)]
    Z=[sin(np.outer(ph,k))@zs, cos(np.outer(ph,k))@(k*zs), -sin(np.outer(ph,k))@(k**2*zs), -cos(np.outer(ph,k))@(k**3*zs)]
    return ph,R,Z
def nae1(rc,zs,nfp,eta,n=61):
    rc=np.array(rc,float); zs=np.array(zs,float)
    ph,R,Z=axis(rc,zs,nfp,n); o=0*ph
    d1=np.stack([R[1],R[0],Z[1]],1); d2=np.stack([R[2]-R[0],2*R[1],Z[2]],1); d3=np.stack([R[3]-3*R[1],3*R[2]-R[0],Z[3]],1)
    dl=np.linalg.norm(d1,axis=1); cr=np.cross(d1,d2); nc=np.linalg.norm(cr,axis=1)
    kap=nc/dl**3; tau=np.einsum('ij,ij->i',cr,d3)/nc**2
    t=d1/dl[:,None]; b=cr/nc[:,None]; nn=np.cross(b,t)
    D=fdiff(n,2*pi/nfp); L=nfp*np.mean(dl)*2*pi/nfp; lp=L/2/pi
    Dl=D/dl[:,None]   # d/dl
    q=eta**2/kap**2
    # sigma' + i(1+sig^2+q^2) + 2 q tau =0  (i=iota/lp, prime = d/dl)
    sig=np.zeros(n); i=-np.mean(2*q*tau)/np.mean(1+q**2)
    for it in range(30):
        res=np.append(Dl@sig+i*(1+sig**2+q**2)+2*q*tau, sig[0])
        J=np.zeros((n+1,n+1)); J[:n,:n]=Dl+np.diag(2*i*sig); J[:n,n]=1+sig**2+q**2; J[n,0]=1
        d=np.linalg.solve(J,-res); sig+=d[:n]; i+=d[n]
        if abs(d).max()<1e-13: break
    return dict(ph=ph,R=R,Z=Z,kap=kap,tau=tau,t=t,n=nn,b=b,sig=sig,iota=i*lp,lp=lp,eta=eta,nfp=nfp,D=D,dl=dl,q=q)
def surffun(a,r):
    """x(phiB,theta) at radius r, first order"""
    n=len(a['ph']); nfp=a['nfp']
    # boozer phi(phi): dphiB/dphi=dl/lp ; nu=phiB-phi periodic
    g=a['dl']/a['lp']-1; k=np.fft.fftfreq(n,1/n)*nfp; gh=np.fft.fft(g); nu=np.zeros(n,complex); nz=(k!=0); nu[nz]=gh[nz]/(1j*k[nz]); nu=np.real(np.fft.ifft(nu)); nu-=nu[0]
    def interp(f,x):
        fh=np.fft.fft(f,axis=0)/n; return np.real(np.tensordot(np.exp(1j*np.outer(x,k)),fh,axes=(1,0)))
    def fun(pB,th):
        p=pB.copy()
        for _ in range(50): p=pB-interp(nu,p)
        X1=a['eta']/a['kap']; Y1s=a['kap']/a['eta']
        base=interp(np.stack([a['R'][0],0*a['ph'],a['Z'][0]],1),p)
        nv=interp(a['n'],p); bv=interp(a['b'],p); x1=interp(X1,p); y1s=interp(Y1s,p); s=interp(a['sig'],p)
        x=base+r*(x1*cos(th))[:,None]*nv+r*(y1s*(sin(th)+s*cos(th)))[:,None]*bv
        c,S=cos(p),sin(p)
        return np.stack([x[:,0]*c-x[:,1]*S,x[:,0]*S+x[:,1]*c,x[:,2]],1)
    return fun
if __name__=='__main__':
    for nm,rc,zs,nfp,eta in [('5.1',[1,.045],[0,.045],3,-.9),('5.2',[1,.265],[0,-.21],4,-2.25),('r2 5.1',[1,.155,.0102],[0,.154,.0111],2,.64),
      ('2022QA',[1,-0.199449520320017,0.0239839546865877,-0.00267077266433249],[0,0.153090987614971,-0.0220380957634702,0.00273207449905532],2,-.546960261227405)]:
        a=nae1(rc,zs,nfp,eta); print(nm,a['iota'],a['kap'].min(),a['kap'].max(),a['tau'].min(),a['tau'].max())
