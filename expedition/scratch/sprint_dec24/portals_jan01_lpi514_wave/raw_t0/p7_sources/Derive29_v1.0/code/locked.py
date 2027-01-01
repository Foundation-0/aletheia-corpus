"""N states of matter with one common phase (Sec. 8).
1 on a line: N channels of a lattice ring; the stiffness of the common phase is N times that of one channel, whatever the lattice; one turn of the phase moves one quantum in every channel. A free 4D Weyl field runs along a line both ways (one Dirac channel); radius^2 of the circle of the phase in self-dual units is 2 per channel
2 the same states in space: the loop has a logarithm of the cut   3 zero-point momentum of one direction for f families   4 N pendula locked together: weight of one slip, exact levels against exp(-sqrt(8) N)"""
import numpy as np, math
def ring(L,phi,disp,mu=0.):      # one Dirac channel on a lattice ring with L sites threaded by the phase phi, half filling ; E/v
    k=(2*np.pi*(np.arange(L)+.5)+phi)/L; e=disp(k); return e
def energy(L,phi,disp): e=np.sort(disp((2*np.pi*(np.arange(L)+.5*((L//2)%2==0))+phi)/L)); return e[:L//2].sum()
cases=(('nearest neighbour',lambda k:-np.cos(k),1.),('with a third neighbour',lambda k:-np.cos(k)+.12*np.cos(3*k),1+.36),('with a fifth neighbour',lambda k:-np.cos(k)-.05*np.cos(5*k),1+.25))
print('1 stiffness of the phase of one channel, 2 pi L [E(phi)-E(0)]/(v phi^2), expected 1:')
for n,d,v in cases:
    r=[]
    for L in(62,202,802): phi=.3; r.append(2*np.pi*L*(energy(L,phi,d)-energy(L,0.,d))/(v*phi**2))
    print('   %-24s'%n,' '.join('%.5f'%x for x in r),'(62, 202, 802 sites)')
L=202; d=cases[0][1]
for N in(1,16,48): E=lambda p:N*energy(L,p,d); R2=2*2*np.pi*L*(E(.3)-E(0))/.09; print('   %2d Weyl fields: %3d currents, radius^2 of the common phase %.3f, radius %.4f'%(N,2*N,R2,R2**.5))
# spectral flow: follow the levels while phi goes 0 -> 2 pi
k=lambda p:(2*np.pi*(np.arange(L)+.5*((L//2)%2==0))+p)/L
kk=(k(0.)+np.pi)%(2*np.pi)-np.pi; occ=np.zeros(L,bool); occ[np.argsort(d(kk))[:L//2]]=True; k2=(k(2*np.pi)+np.pi)%(2*np.pi)-np.pi
R=np.sum(occ&(k2>0)&(d(k2)>1e-9))-0; Lh=np.sum(~occ&(k2<0)&(d(k2)<-1e-9)); print('   one turn of the phase: %d quantum above the sea on one side and %d hole on the other, in every channel; for 48 fields 48 + 48 = 96'%(R,Lh))
print('2 in space one state of matter adds L/12 pi to 4/alpha, L = ln(cut/scale): for L = 1, 5.6, 37.7:',' '.join('%.3f'%(x/12/np.pi) for x in(1,5.58,12*np.pi)))
e=1e-3
def zp(c): x=(np.arange(200000)+.5); return -c*(np.sum(x*np.exp(-e*x))-1/e**2)          # regularised sum of -(n+1/2) for c complex modes running one way
print('3 zero-point momentum of the currents in one direction, 16 per family:',' ; '.join('%d: %.4f'%(f,zp(16*f)) for f in range(1,7)),' (whole for three and six)')
def pend(N,M=60):                # H = q^2/N + N (1 - cos 2 theta), theta has period 2 pi ; even and odd q separate
    out=[]
    for odd in(0,1): q=np.arange(-M,M+1)*2+odd; H=np.diag(q**2/N+N)-.5*N*(np.eye(len(q),k=1)+np.eye(len(q),k=-1)); out.append(H)
    return out
import mpmath as mp; mp.mp.dps=60
def split(N,M=40):
    E=[]
    for odd in(0,1):
        q=[2*j+odd for j in range(-M,M+1)]; n=len(q)
        # lowest eigenvalue by inverse iteration in high precision (tridiagonal)
        s=mp.mpf(np.linalg.eigvalsh(pend(N,M)[odd])[0]); x=[mp.mpf(1)]*n
        for it in range(6):
            a=[mp.mpf(qq)**2/N+N-s for qq in q]; b=-mp.mpf(N)/2; c=[0]*n; dd=[0]*n; c[0]=b/a[0]; dd[0]=x[0]/a[0]
            for i in range(1,n): m=a[i]-b*c[i-1]; c[i]=b/m; dd[i]=(x[i]-b*dd[i-1])/m
            y=[0]*n; y[-1]=dd[-1]
            for i in range(n-2,-1,-1): y[i]=dd[i]-c[i]*y[i+1]
            nn=mp.sqrt(sum(t*t for t in y)); mu=sum(u*w for u,w in zip(x,y))/sum(u*u for u in x); s=s+1/mu if it>0 else s; x=[t/nn for t in y]
            if it==0:
                r=sum((mp.mpf(qq)**2/N+N)*t*t for qq,t in zip(q,x))+2*b*sum(x[i]*x[i+1] for i in range(n-1)); s=r+mp.mpf(10)**-25
        r=(sum((mp.mpf(qq)**2/N+N)*t*t for qq,t in zip(q,x))+2*b*sum(x[i]*x[i+1] for i in range(n-1)))/sum(t*t for t in x); E.append(r)
    return E[1]-E[0]
S1=np.trapezoid(np.sqrt(2)*np.abs(np.sin(np.linspace(0,np.pi,200001))),np.linspace(0,np.pi,200001)) if hasattr(np,'trapezoid') else 2*2**.5
print('4 action of one slip of a phase with H = q^2 + 1 - cos 2 theta: %.6f = sqrt 8'%S1)
D={N:split(N) for N in(2,3,4,6,8,10,12)}; f=lambda N:mp.log(D[N])
koch=lambda N:mp.mpf(32)/N*mp.sqrt(2/mp.pi)*(mp.mpf(N)**2/2)**mp.mpf('.75')*mp.exp(-mp.sqrt(8)*N)
for N in D: print('   N = %2d locked: splitting %.4e, over the known formula %.4f'%(N,D[N],D[N]/koch(N)))
print('   slope of ln(splitting/sqrt N) per state, N = 8 to 12: %.4f ; sqrt 8 = %.4f'%(-(f(12)-f(8)-mp.log(mp.sqrt(mp.mpf(12)/8)))/4,8**.5)); print('   96 of them: exponent %.2f ; the dark energy of Table 1 has %.2f, for 1/delta^2 = 96 %.2f'%(8**.5*96,8**.5*9.7892**2,8**.5*96))
pre=32/96*math.sqrt(2/math.pi)*(96**2/2)**.75/2; print('   factor in front of the exponential for one set in a Planck volume: %.0f, needed %.4f, ratio %.1e'%(pre,1.63/(8**.5*96),pre/(1.63/(8**.5*96))))
