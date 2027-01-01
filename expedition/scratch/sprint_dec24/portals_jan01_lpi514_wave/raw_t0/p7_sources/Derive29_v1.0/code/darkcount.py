"""How many dark tens do the data count?  (Sec. 8)
The sum of squared charges over all fields is 768 = 8 x 96 for one dark ten (7.83 x 96 without, 8.17 x 96 with two), and k = 1/sqrt(96 x sum) if this is the rule.
1 the forces: each dark ten (weak doublets at 1.07 TeV, coloured part at k v_R) moves them ; n from the three forces and m_H alone
2 the families: k free ; n from the ratio of the two sums   3 chi^2 of all 22 numbers for n = 0, 1, 2 with and without the rule for k"""
import types, io, contextlib, math, numpy as np
with contextlib.redirect_stdout(io.StringIO()): import fit as F, model as MO, above as AB
import running as RN, data as D
from scipy.optimize import minimize_scalar, minimize, brentq
src=open(AB.__file__).read(); a="4*(TENB[0]+TEDB[0])"; b="4*(TENB[1]+TEDB[1])"; c="if m>dark[0]: L.append(((1,2,(.5,-.5)),TEND))"; d="if m>dark[1]: L.append(((3,1,(-1/3,1/3)),TEN))"
for x in(a,b,c,d): assert src.count(x)==1
MOD={}
def above(n):
    if n not in MOD:
        s=src.replace(a,"(3+%d)*(TENB[0]+TEDB[0])"%n).replace(b,"(3+%d)*(TENB[1]+TEDB[1])"%n).replace(c,"if m>dark[0]: L.extend([((1,2,(.5,-.5)),TEND)]*%d)"%n).replace(d,"if m>dark[1]: L.extend([((3,1,(-1/3,1/3)),TEN)]*%d)"%n)
        m=types.ModuleType('above%d'%n); m.__dict__['__file__']=AB.__file__; exec(compile(s.split("if __name__=='__main__'")[0],'above%d'%n,'exec'),m.__dict__); MOD[n]=m
    return MOD[n]
def use(n):
    MO.AB=above(n); MO._c.clear(); ex=lambda z:dict(L3=[math.log(z['k']*z['vR'])]*n+[math.log(q*z['vR']) for q in z['tens'][0]],Ld=[math.log(z['md'])]*n+[math.log(q*z['vR']) for q in z['tens'][1]]); MO.extra=ex; F.extra=ex
def chi(n,r,kf=1.):
    use(n); return F.chi2(F.predict(r,k=kf*r**-2/8**.5))
if __name__=='__main__':
    use(1); r=9.7892; base=MO.scales(r)['inv']; INV={}
    for n in(0,1,2): use(n); INV[n]=MO.scales(r)['inv']
    use(1); print('   check: with one dark ten the numbers of the article, largest difference %.1e'%np.max(np.abs(INV[1]-base)))
    s=np.array([math.hypot(D.TH['inv'],x) for x in(.01,.01,.07)]); M=F.MEASF if hasattr(F,'MEASF') else MO.MEASF
    for n in(0,1,2): print('1 %d dark tens: 1/alpha_Y, 2, 3 = %.2f %.2f %.2f (measured %.2f %.2f %.2f), chi2 %.1f'%(n,*INV[n],*M,np.sum(((INV[n]-M)/s)**2)))
    # the count as a continuous number, delta free with the length of the other data (9.793(9) from the nine masses)
    def inv(n,x): return INV[1]+(n-1)*((INV[2]-INV[0])/2)+(x-r)*dI
    use(1); dI=(MO.scales(r+.02)['inv']-MO.scales(r-.02)['inv'])/.04
    f=lambda q:np.sum(((inv(q[0],q[1])-M)/s)**2)+((q[1]-9.793)/.009)**2
    g=minimize(f,[1,9.79],method='Nelder-Mead',options=dict(xatol=1e-7,fatol=1e-9)); h=.05; A=np.array([[f([g.x[0]+i*h,g.x[1]+j*.005]) for j in(-1,0,1)] for i in(-1,0,1)]); H=np.array([[(A[2,1]+A[0,1]-2*A[1,1])/h**2,(A[2,2]-A[2,0]-A[0,2]+A[0,0])/(4*h*.005)],[0,(A[1,2]+A[1,0]-2*A[1,1])/.005**2]]); H[1,0]=H[0,1]; e=math.sqrt(2*np.linalg.inv(H)[0,0])
    print('   from the three forces: n = %.2f(%.0f)'%(g.x[0],100*e))
    # families: k free
    res={}
    for lab,sel in(('all 22',None),):
        q=lambda x:chi(1,x[1],x[0])[0]; m=minimize(q,[1.,9.79],method='Nelder-Mead',options=dict(xatol=2e-5,fatol=2e-3,initial_simplex=[[1.,9.79],[1.003,9.79],[1.,9.80]])); kf,rb=m.x
        u,w=.002,.01; A=np.array([[q([kf+i*u,rb+j*w]) for j in(-1,0,1)] for i in(-1,0,1)]); H=np.array([[(A[2,1]+A[0,1]-2*A[1,1])/u**2,(A[2,2]-A[2,0]-A[0,2]+A[0,0])/(4*u*w)],[0,(A[1,2]+A[1,0]-2*A[1,1])/w**2]]); H[1,0]=H[0,1]; C=2*np.linalg.inv(H); ek=math.sqrt(C[0,0])
        R=8/kf**2; eR=2*R*ek/kf; print('2 k free, all 22 numbers: k = %.4f(%.0f) delta^2/sqrt 8, 1/delta = %.4f(%.0f), chi2 %.2f ; ratio of the sums %.2f(%.0f), number of dark tens %.2f(%.0f)'%(kf,1e4*ek,rb,1e4*math.sqrt(C[1,1]),m.fun,R,100*eR,6*(R-47/6),100*6*eR))
    for n in(0,1,2):
        kf=math.sqrt(8/(47/6+n/6)); t=minimize_scalar(lambda x:chi(n,x)[0],bracket=(9.77,9.80),tol=1e-4); t1=minimize_scalar(lambda x:chi(1,x,kf)[0],bracket=(9.77,9.80),tol=1e-4); print('3 n = %d: in the forces only, chi2 %.1f at 1/delta %.3f ; in the rule for k only (factor %.4f), chi2 %.1f at %.3f'%(n,t.fun,t.x,kf,t1.fun,t1.x))
