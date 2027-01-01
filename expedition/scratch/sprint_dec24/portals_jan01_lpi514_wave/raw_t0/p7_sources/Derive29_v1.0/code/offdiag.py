"""The quarks see only the three entries of K off the diagonal (Astra).  Fix them by the quarks, then W and H by e and mu, and compute tau.  Also: the angle of the lost direction, and how many simple angles would fix delta."""
from fast import *; import json; from fractions import Fraction; from scipy.optimize import least_squares, brentq
R0=9.7892; E=env(R0)
def five(a,b,c,W,H): return np.array([W,H,a/W,b/a,(c-W*b/a)/H])        # a = K12, b = K13, c = K23
def quarks(q,md):
    P=out(R0,K5(five(*q,10.8,.5)),E); ix=[IX[n] for n in(('b','s','d') if md else('b','s'))]; d=np.log(P['m'])-E['ly']; C=E['C']+np.diag([D.TH['mass']]*9)**2; L=np.linalg.cholesky(np.linalg.inv(C[np.ix_(ix,ix)])).T
    return np.r_[L@d[ix],[(x-D.CKM[n][0])/D.CKM[n][1] for n,x in zip(('Vus','Vcb','Vub','gamma'),P['V'])]]
if __name__=='__main__':
    x=simple5(R0); K0=K5(x); rng=np.random.default_rng(1); W,H=12.3,.61; A=out(R0,K0,E); B=out(R0,K5(five(K0[0,1],K0[0,2],K0[1,2],W,H)),E); print('quarks with other W, H but the same three entries: largest change %.1e'%max(np.abs(np.array(A['V'])/np.array(B['V'])-1).max(),max(abs(A['m'][IX[n]]/B['m'][IX[n]]-1) for n in 'dsb')))
    for md in(False,True):
        g=least_squares(lambda q:quarks(q,md),[K0[0,1],K0[0,2],K0[1,2]],x_scale=[7,1.5,3]); a,b,c=g.x
        f=lambda h:np.array([math.log(out(R0,K5(five(a,b,c,*h)),E)['m'][IX[n]])-E['ly'][IX[n]] for n in('e','mu')]); h=least_squares(f,[10.79,.5],x_scale=[10,.5]).x; P=out(R0,K5(five(a,b,c,*h)),E)
        print('quarks %s m_d: K12 %.3f K13 %.3f K23 %.3f (Eq. 6: %.3f %.3f %.3f) chi2 %.1f ; e and mu then W %.2f H %.3f ; tau %+.2f %%'%('with' if md else 'without',a,b,c,K0[0,1],K0[0,2],K0[1,2],2*g.cost,*h,100*(P['m'][IX['tau']]/math.exp(E['ly'][IX['tau']])-1)))
    J=json.load(open('kdata.json'))['all']; ang=lambda q:math.degrees(math.acos(abs(np.cross([q[2],1,q[3]],[0,q[4],1])[0])/np.linalg.norm(np.cross([q[2],1,q[3]],[0,q[4],1])))); s=[ang(q) for q in rng.multivariate_normal(J['x'],J['C'],20000)]; print('lost direction to the first family, five numbers free: %.2f +- %.2f degrees'%(ang(J['x']),np.std(s)))
    def dirs(r):
        c=np.array([2/3,1,2/r]); s=np.array([0,1.5,1]); w,U=np.linalg.eigh(Kof(r)); return [U[:,0],U[:,1],U[:,2],c/np.linalg.norm(c),s/np.linalg.norm(s),*np.eye(3)]
    S=sorted({Fraction(i,j) for j in range(1,5) for i in range(j+1)}); lo,hi=9.0,10.6; G=np.linspace(lo,hi,321); DD=[dirs(r) for r in G]; sol=[]
    for i in range(8):
        for j in range(i+1,8):
            for fr in S:
                z=np.array([float(d[i]@d[j])**2-float(fr) for d in DD])
                for k in np.where(z[:-1]*z[1:]<0)[0]: sol.append(brentq(lambda r:float(dirs(r)[i]@dirs(r)[j])**2-float(fr),G[k],G[k+1]))
    print('simple angles (cos^2 = 0, 1/4, 1/3, 1/2, 2/3, 3/4, 1) between 8 directions: %d solutions for 1/delta between %.1f and %.1f:'%(len(sol),lo,hi),[round(x,4) for x in sorted(sol)],'; expected within 2 errors of 9.794(8): %.2f'%(len(sol)/(hi-lo)*.032))
    a=np.array([1,2*math.sqrt(2)*.5,.25]); b=np.array([1,2*math.sqrt(2)*math.sqrt(2),2.]); t=(1+1/R0)/2; n2=(1+R0+9/8)/(1+t*t); a=a/a[1]*math.sqrt(n2); b=b/b[1]*t*math.sqrt(n2); Ks=np.outer(a,a)+np.outer(b,b)-.5*np.eye(3)
    print('two turned states of spin 1, middle doubled (Astra): distance from K + 1/2 %.2f %% ; chi2 %.0f'%(100*np.linalg.norm(Ks-K0)/np.linalg.norm(K0+.5*np.eye(3)),sum(parts(R0,out(R0,Ks)).values())))
