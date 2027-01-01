"""Astra's rounds 8 and 9 on 1.0-rc1, calculated anew with the programs of this article.
1 squared charge under the turn of one plane (h = 2 e_i), summed over all states: light matter 96, all fields of Eq. (2) with the dark ten 768 = 8 x 96; only for three families   2 Eq. (11) with the full matrices at 1/delta^2 = 96
3 what the term Y^-2 does to m_d/m_s   4 the weak scale from the energies of the three charged states   5 a product of the muon's life and the splitting of the neutrinos in which v drops out   6 ratios of light quarks with the factor 1.020"""
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): from eon import *; import low
from fast import *
import itertools
def sumsq(W,h=(2,0,0,0,0)): return sum((sum(a*b for a,b in zip(w,h)))**2 for w in W)
W16=[tuple(s/2 for s in e) for e in itertools.product((1,-1),repeat=5) if math.prod(e)==1]; W10=[tuple(s if j==i else 0 for j in range(5)) for i in range(5) for s in(1,-1)]; W45=[tuple((s if k==i else t if k==j else 0) for k in range(5)) for i,j in itertools.combinations(range(5),2) for s in(1,-1) for t in(1,-1)]+[(0,)*5]*5
if __name__=='__main__':
    a,b,c=sumsq(W16),sumsq(W10),sumsq(W45); print('1 sum of h^2: spinor %g, ten %g, 45 turns %g'%(a,b,c)); L=lambda f:2*f*a; A=lambda f,dark=1:2*f*(a+b+c)+2*dark*b+2*c+c+2*a
    print('   light matter %g ; all fields %g, ratio %g ; without the dark ten %.3f, with two of them %.3f'%(L(3),A(3),A(3)/L(3),A(3,0)/L(3),A(3,2)/L(3))); print('   field by field: families %g, partners of u,c,t %g, three tens %g, dark ten %g, vectors %g, twist %g, Higgs spinor %g'%(6*a,6*c,6*b,2*b,2*c,c,2*a)); print('   ratio for f = 1 to 6 families:',' '.join('%.3f'%(A(f)/L(f)) for f in range(1,7)))
    n=0
    for h in itertools.product(range(-3,4),repeat=5):
        if sum(h)%2==0 and any(h): q={abs(sum(x*y for x,y in zip(w,h))) for w in W16}; n+=len(q)==1
    print('   turns with whole numbers up to 3 under which all 16 have the same charge up to a sign: %d (one plane only)'%n)
    r=math.sqrt(96); E=env(r); P=out(r,Kof(r),E); m=dict(zip(RN.NM,P['m'])); print('2 at 96: m_tau/m_mu = %.2f (short form %.2f), v/m_mu = %.0f (%.0f), m_t/m_c = %.1f (%.1f)'%(m['tau']/m['mu'],288**.5,1/m['mu'],384**1.25,m['t']/m['c'],96**1.25))
    r=R0; k=r**-2/8**.5; y2=k/math.sqrt(r); Y=y2*np.array([1/r,1,r]); K=Kof(r); Q=np.diag([1.5,.5,r+.5])+.5j*(nn@K-K@nn); N=np.diag(1/Y)@(-y2*Q)@np.diag(1/Y); E=env(r)
    def qk(y):
        w,U=np.linalg.eigh(y*np.diag(Y**-2.)+N.conj().T@N); i=np.argsort(-w); A_=np.diag([1,1,math.sqrt(1-E['shQ'])])@U[:,i]@np.diag(w[i]**-.5); u,s,_=np.linalg.svd(A_); i=np.argsort(s); return s[i],mixing(u[:,i])
    m1,V1=qk(1.); m0,V0=qk(0.); print('3 m_d/m_s = %.5f, without Y^-2 %.5f (%+.1f %%), measured %.5f ; without it m_b %+.0f %%, m_s %+.1f %%, |V_ub| %+.0f %%'%(m1[0]/m1[1],m0[0]/m0[1],100*(m1[0]/m1[1]/(m0[0]/m0[1])-1),1/19.8,100*(m0[2]/m1[2]-1),100*(m0[1]/m1[1]-1),100*(V0[2]/V1[2]-1)))
    x=.28; print('4 v from the energies of the charged states (0.59, 92(2), 1400(100) MeV), strong scale as v^%.2f:'%x,' '.join('%s %.0f'%(n,174.1*(e/f)**(1/(1-x))) for n,e,f in(('e',.59,.511),('mu',90,105.66),('mu',94,105.66),('tau',1300,1776.9),('tau',1500,1776.9))),'GeV')
    PP=predict(R0); lm=low.lowmass(PP); w=PP['w']; GF=1/(2*math.sqrt(2)*VF**2); hb=6.582119569e-25; mu_=lm['mu']; me_=lm['e']; xx=(me_/mu_)**2; fx=1-8*xx+8*xx**3-xx**4-12*xx*xx*math.log(xx); al=1/136.; G=GF**2*mu_**5/(192*PI**3)*fx*(1+al/2/PI*(25/4-PI**2)); tau=hb/G*1e6; dm=(w[2]**2-w[0]**2); mt=2.1969811; md=2.506e-3
    print('5 muon lives %.3f mus (2.197), splitting %.3e eV^2 (2.506e-3): life^4 x splitting = %.4f, measured %.4f, ratio %.3f ; error: 20 x 0.6 %% and 10 %% = %.0f %%'%(tau,dm,tau**4*dm,mt**4*md,tau**4*dm/(mt**4*md),100*math.hypot(.12,.10)))
    import mdfix
    Kq=Kof(R0)
    for t in(1.,1.020): Qt=-.5*np.eye(3)+(1+R0)*np.diag([0,0,1.])+t*(np.diag([2.,1,0])+.5j*(nn@Kq-Kq@nn)); w_,U=np.linalg.eigh(np.diag(Y**-2.)+(np.diag(1/Y)@(-y2*Qt)@np.diag(1/Y)).conj().T@(np.diag(1/Y)@(-y2*Qt)@np.diag(1/Y))); i=np.argsort(-w_); s_=np.linalg.svd(np.diag([1,1,math.sqrt(1-E['shQ'])])@U[:,i]@np.diag(w_[i]**-.5))[1][::-1]; print('6 twist times %.3f: m_s/m_d = %.2f, m_d %+.1f %%, m_u/m_d = %.3f'%(t,s_[1]/s_[0],100*(s_[0]/m1[0]-1),.4254*m1[0]/s_[0]))
