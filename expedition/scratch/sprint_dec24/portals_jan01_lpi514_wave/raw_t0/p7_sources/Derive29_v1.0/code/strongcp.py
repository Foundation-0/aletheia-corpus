"""The strong phase beyond tree level. In universal seesaws with parity it vanishes at tree level and at one loop, and comes back at two loops with the flavour traces (Banno, Hisano, Kitahara, Osamura, arXiv:2610.39697, Eq. 3.30)
   T1 = Im Tr(A_u^a A_u^b B_d^c) ,  T2 = Im Tr(A_d^a A_d^b B_u^c) ,  A^a_ij = x_ia x*_ja ,  B^a_ij = x_ia (x^-1)_aj ,  x = couplings in the basis where the partners' own masses are diagonal, each times 1/(16 pi^2)^2 and a loop function.
Here the up quarks are diagonal (x_u diagonal, real) and x_d = Y U with Y real and diagonal, U the eigenvectors of Q.  Then B_d^c has the real diagonal |U_ic|^2, so T1 = 0 exactly, and T2 goes with the fourth power of the lengths Y.
Why no term Tr(A_u A_d A_u m_d^-1), which would not vanish: in the order up - down - up the two charged Higgs fields of one side are both phi+ (d_L -> U_R and D_R -> u_L), and these do not contract; what is left of this order is a product of two vertex corrections, and det((0,B),(C,M)) = -+ det B det C does not see M.
Partners lighter than v_R: the propagator of D is then M [p^2 + v_R^2 (Y^2+M^2)]^-1, and the diagonal of M [..]^-1 M is still real, so T1 vanishes there, too."""
import numpy as np, math, itertools
from model import *
r=9.7892; F=families(r); k=F['k']; Y=F['Y']; K=F['K']; Q=np.diag([1.5,.5,r+.5])+.5j*(nn@K-K@nn); w,U=np.linalg.eigh(Q); xd=np.diag(Y)@U; xi=np.linalg.inv(xd); L=(16*math.pi**2)**-2
def T(xu,show=True):
    ui=np.linalg.inv(xu); A=lambda x,a:np.outer(x[:,a],x[:,a].conj()); B=lambda x,i,a:np.outer(x[:,a],i[a,:]); R=range(3)
    t1=max(abs(np.trace(A(xu,a)@A(xu,b)@B(xd,xi,c)).imag) for a in R for b in R for c in R); t2=max(abs(np.trace(A(xd,a)@A(xd,b)@B(xu,ui,c)).imag) for a in R for b in R for c in R); return t1,t2
if __name__=='__main__':
    print('lengths Y of the families: %s ; partners of d, s, b, own masses over v_R: %s'%(np.array2string(Y,precision=3),np.array2string(k/math.sqrt(r)*np.abs(w),precision=3)))
    t1,t2=T(.55*np.eye(3)); print('our matrices (vertex of the up quarks .55, diagonal): T1 = %.1e, T2 = %.1e ; times 1/(16 pi^2)^2: %.1e and %.1e'%(t1,t2,t1*L,t2*L))
    rng=np.random.default_rng(0); v=[]
    for t in range(2000):
        H=rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)); q,_=np.linalg.qr(np.eye(3)+.1*(H-H.conj().T)); v.append(T(.55*q))
    v=np.median(np.array(v),axis=0); print('if the up quarks were turned by some 10 per cent: T1 = %.1e, T2 = %.1e ; times 1/(16 pi^2)^2: %.1e and %.1e ; bound on the phase 1e-10'%(*v,*(v*L)))
    for eps in(.1,.01,1e-3,1e-4):
        q=[]; rng=np.random.default_rng(1)
        for t in range(300): H=rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)); W_,_=np.linalg.qr(np.eye(3)+eps*(H-H.conj().T)); q.append(T(.55*W_)[0]*L)
        q1=[]; rng=np.random.default_rng(1)
        for t in range(300): H=rng.normal(size=(3,3)); W_,_=np.linalg.qr(np.eye(3)+eps*(H-H.T)); q1.append(T(.55*W_)[0]*L)
        print('   up quarks turned by about %.0e: T1/(16 pi^2)^2 = %.1e with phases, %.1e by a real rotation'%(eps,np.median(q),np.median(q1)))
    print('neutron: 2.4e-16 e cm times the phase = %.0e e cm for a loop function of 1 to 10 ; CKM alone 1e-32'%(2.4e-16*t2*L*3))
