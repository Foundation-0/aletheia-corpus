"""Sol's repair of the down quark (round 10), calculated anew: the wave with two turns feeds back on itself, Q' = (Q^-1 - g P)^-1, P = diag(1,0,0), with g = alpha_3(v_R).
chi^2 of all numbers ; g left free ; the same with another wave fed back ; the same in K (leptons) ; other strengths"""
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): from eon import *; from fast import IX
import data as D
def Qof(r): K=Kof(r); return np.diag([1.5,.5,r+.5])+.5j*(nn@K-K@nn)
def outQ(r,Q,K=None,E=None):
    E=E or env(r); K=Kof(r) if K is None else K; k=r**-2/8**.5; y2=k/math.sqrt(r); Y=y2*np.array([1/r,1,r]); ml,Ul,Nl=light(-y2*K,Y); mq,Uq,_=light(-y2*Q,Y)
    A=np.diag([1,1,math.sqrt(1-E['shQ'])])@Uq@np.diag(mq); u,s,_=np.linalg.svd(A); i=np.argsort(s); mq,Uq=s[i],u[:,i]
    Ci=np.diag([1,1,1/math.sqrt(1-E['shT'])]); H=np.diag(Y**-2.)+Nl.T@Nl; w,Ul=np.linalg.eigh(Ci@H@Ci); i=np.argsort(-w); ml=w[i]**-.5; Ul=Ul[:,i]; B=(Nl@Ci@Ul)*ml
    up=upq(r); m=np.array([.5,mq[2],ml[2],up[1],mq[1],ml[1],up[0],mq[0],ml[0]]); V=mixing(Uq); w,p,mbb,sw,Q_=neutrinos(dict(B=B),up,E['f'],E['vR'],VF,E['fK'])
    return dict(m=m,V=(V[0],V[1]/E['fV'],V[2]/E['fV'],V[3]),w=w,p=p,mbb=mbb,E=E)
def fb(M,g,i): P=np.zeros((3,3)); P[i,i]=1; return np.linalg.inv(np.linalg.inv(M)-g*P)
def X(r,g,i=0): o=outQ(r,fb(Qof(r),g,i)); return sum(parts(r,o).values()),o
ALPHA3=predict(9.7892)['o']['g'][2]**2/(4*PI)
if __name__=='__main__':
    for nm,r in(('1/delta = 9.7892',9.7892),('1/delta^2 = 96',96**.5)):
        x0,o0=X(r,0.); P=predict(r); a3=P['o']['g'][2]**2/(4*PI); x1,o1=X(r,a3); f=minimize_scalar(lambda g:X(r,g)[0],bracket=(.03,.04)); h=.004; e=math.sqrt(2/((X(r,f.x+h)[0]+X(r,f.x-h)[0]-2*f.fun)/h**2)); j=IX['d']
        print('%s: chi2 %.1f without, %.1f with g = alpha_3(v_R) = %.5f = 1/%.2f ; g free: %.4f(%.0f), chi2 %.1f'%(nm,x0,x1,a3,1/a3,f.x,1e4*e,f.fun))
        d0=math.exp(o0['E']['ly'][j]); print('   m_d %+.1f %% -> %+.1f %% of the measured one ; V_us %.4f -> %.4f, V_cb %.4f -> %.4f, V_ub %.5f -> %.5f, gamma %.1f -> %.1f ; m_s %+.2f %%, m_b %+.2f %%'%(100*(o0['m'][j]/d0-1),100*(o1['m'][j]/d0-1),o0['V'][0],o1['V'][0],o0['V'][1],o1['V'][1],o0['V'][2],o1['V'][2],o0['V'][3],o1['V'][3],100*(o1['m'][IX['s']]/o0['m'][IX['s']]-1),100*(o1['m'][IX['b']]/o0['m'][IX['b']]-1)))
        print('   ratios m_s/m_d = %.1f, m_u/m_d = %.3f'%(o1['m'][IX['s']]/o1['m'][j]*18.9/(o0['m'][IX['s']]/o0['m'][j]),.4254*o0['m'][j]/o1['m'][j]))
    r=9.7892; print('another wave fed back with the same strength: one turn %.1f, none %.1f ; all three %.1f'%(X(r,a3,1)[0],X(r,a3,2)[0],sum(parts(r,outQ(r,np.linalg.inv(np.linalg.inv(Qof(r))-a3*np.eye(3)))).values())))
    for nm,g in(('alpha_U',4/(r*r+1+1/r/r)),('alpha_2(v_R)',P['o']['g'][1]**2/4/PI),('delta/3',1/r/3),('delta^2',1/r/r),('2 alpha_3/pi',2*a3/PI),('2 alpha_3/3',2*a3/3),('3 alpha_3/4',.75*a3),('4 alpha_3/3',4*a3/3),('k',r**-2/8**.5)): print('   g = %-14s %.4f: chi2 %.1f'%(nm,g,X(r,g)[0]))
    Kg=fb(Kof(r),a3,0); print('the same feedback in K, too (leptons and neutrinos): chi2 %.0f'%sum(parts(r,outQ(r,fb(Qof(r),a3,0),Kg)).values()))
    print('p of chi2 for 23: %.2f'%ch2.sf(X(9.7892,a3)[0],23))
