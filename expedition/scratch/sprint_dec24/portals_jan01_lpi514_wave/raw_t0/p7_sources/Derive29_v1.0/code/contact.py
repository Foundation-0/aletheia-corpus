"""A direct term in the first diagonal entry (left d with right d): how much repairs m_d, and what else does it move?"""
from mdfix import *
def full(eps,vR=1.,v=1e-5):
    D_=np.diag([1.5,.5,RB+.5]).astype(complex); M=-y2*(D_+.5j*(nn@K-K@nn)); up=np.zeros((3,3),complex); up[0,0]=eps*v
    m=np.block([[up,v*np.diag(Y)],[vR*np.diag(Y),vR*M]]); U,S,Vh=np.linalg.svd(m); i=np.argsort(S)[:3]; u=U[:3,i]; return S[i]/v,u
m0,u0=full(0.)
if __name__=='__main__':
    print('md over rule %.4f'%(m0[0]/P['m'][I['d']]),'Vus %.4f'%mixing(u0)[0])
    for f in(-.08,-.06,-.05,.05,.06,.08):
        for ph,nm in((1,'real'),(1j,'imag')):
            m,u=full(f*m0[0]*ph); V=mixing(u); print('%+.2f m_d %s: m_d x %.4f  m_s x %.4f  Vus %.4f  Vcb x %.4f Vub x %.4f gamma %.1f'%(f,nm,m[0]/m0[0],m[1]/m0[1],V[0],V[1]/mixing(u0)[1],V[2]/mixing(u0)[2],V[3]))
    e=.056*m0[0]; print('size at v_R: %.2e v = %.0f keV ; as v vR/M_X: M_X = %.2e GeV ; electron over this term %.3f'%(e,e*VF*1e6,z['vR']/e,P['m'][I['e']]/e))
