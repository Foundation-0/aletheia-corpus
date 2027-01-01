"""The charged leptons with all heavy states explicitly: 3 light and 3 heavy families and the charged part of the triplet, 7 x 7.
Light masses and the shares B of the light doublets in the families, against the formulas used in model.py (a correction by Astra, round 2)."""
from fit import *
if __name__=='__main__':
    P=predict(9.7892); F=P['F']; sh=P['z']['shT']; k=F['k']; Y=F['Y']; M=-(k/math.sqrt(9.7892))*F['K']; mu=P['z']['parts']['T']; g=math.sqrt(sh/(1-sh))*mu
    for eps in(1e-3,1e-5):
        m=np.zeros((7,7)); m[:3,3:6]=eps*np.diag(Y); m[2,6]=g; m[3:6,:3]=np.diag(Y); m[3:6,3:6]=M; m[6,6]=mu      # rows e^c, E^+, T^+ ; columns e, E^-, T^- ; in units of v_R
        U,S,V=np.linalg.svd(m); i=np.argsort(S)[:3]; B=V[i][:,:3].T; B=B*np.sign(np.diag(B.T@F['B']))
        print('v/v_R = %.0e: light masses, explicit over formula'%eps,np.round(S[i]/eps/F['ml'],8),' shares B, largest difference %.1e'%np.abs(B-F['B']).max())
    old=np.array(light(M,Y)[2]@light(M,Y)[1])*light(M,Y)[0]*np.array([1,1,math.sqrt(1-sh)]); print('the form of version 0.1 (share also taken from the doublet): largest difference %.1e'%np.abs(np.abs(old)-np.abs(B)).max()); print('share of tau_R %.3f, of b_L %.3f'%(sh,P['z']['shQ']))
