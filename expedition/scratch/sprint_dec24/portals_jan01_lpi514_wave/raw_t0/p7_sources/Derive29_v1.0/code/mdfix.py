"""Which entries of the quarks' matrix would have to change so that m_d comes out?  Entries: D11, D22, D33 - r, and the factors of K12, K23, K13 (rule: 3/2, 1/2, 1/2 ; 1/2, 1/2, 1)."""
from fit import *; import itertools; from scipy.optimize import minimize, least_squares
RB=9.7892; P=predict(RB); z=P['z']; y=P['y']; C=P['C']+np.diag([.005]*9)**2; o=P['o']; I={n:i for i,n in enumerate(RN.NM)}; ix=[I[n] for n in 'dsb']; Cq=C[np.ix_(ix,ix)]; Lq=np.linalg.cholesky(np.linalg.inv(Cq)).T
K=Kof(RB); k=z['k']; y2=k/math.sqrt(RB); Y=y2*np.array([1/RB,1,RB]); R0=np.array([1.5,.5,.5,.5,.5,1.]); NMs=('D11','D22','D33-r','c12','c23','c13')
def res(p):
    D_=np.diag([p[0],p[1],RB+p[2]]).astype(complex); M=D_.copy()
    for (i,j),c in(((0,1),p[3]),((1,2),p[4]),((0,2),p[5])): M[i,j]=1j*c*K[i,j]; M[j,i]=-1j*c*K[i,j]
    mq,Uq,_=light(-y2*M,Y); A=np.diag([1,1,math.sqrt(1-z['shQ'])])@Uq@np.diag(mq); u,s,_=np.linalg.svd(A); i=np.argsort(s); mq,Uq=s[i],u[:,i]
    V=mixing(Uq); e=Lq@np.log(mq/y[ix]); return np.array([*e,(V[0]-.22517)/.00068,(V[1]/o['fV']-.04189)/.00075,(V[2]/o['fV']-.003763)/.000086,(V[3]-66.1)/1.4]),mq,V
c=lambda p:(res(p)[0]**2).sum()
if __name__=='__main__':
    print('rule: chi2 of the 7 quark numbers %.1f'%c(R0))
    for n in(1,2,3):
        out=[]
        for s in itertools.combinations(range(6),n):
            best=None
            for st in range(4 if n>1 else 1):
                rng=np.random.default_rng(st); x0=R0[list(s)]*(1+(.15*rng.normal(size=n) if st else 0))
                f=lambda q:res(np.array([q[s.index(i)] if i in s else R0[i] for i in range(6)]))[0]
                g=least_squares(f,x0,x_scale=np.abs(R0[list(s)])*.1)
                if best is None or 2*g.cost<best[0]: best=(2*g.cost,g.x)
            out.append((best[0],s,best[1]))
        out.sort(key=lambda t:t[0])
        for q,s,x in out[:6]: print('%d free: chi2 %.1f  '%(n,q),'  '.join('%s=%.3f'%(NMs[i],v) for i,v in zip(s,x)))
    best=[]
    for st in range(60):
        rng=np.random.default_rng(100+st); x0=R0*(1+.4*rng.normal(size=6)); g=least_squares(lambda q:res(q)[0],x0,x_scale=np.abs(R0)*.1,max_nfev=400); best.append((2*g.cost,g.x))
    best.sort(key=lambda t:t[0]); print('all six free:'); seen=[]
    for q,x in best:
        if all(abs(q-s)>.05 for s in seen): seen.append(q); e,mq,V=res(x); print('   chi2 %.2f '%q,'  '.join('%s=%.3f'%(a,b) for a,b in zip(NMs,x)),'| m_d/meas %.3f m_s %.3f m_b %.3f Vus %.4f Vcb %.4f Vub %.5f g %.1f'%(*(mq/y[ix]),V[0],V[1]/o['fV'],V[2]/o['fV'],V[3]))
        if len(seen)>7: break
