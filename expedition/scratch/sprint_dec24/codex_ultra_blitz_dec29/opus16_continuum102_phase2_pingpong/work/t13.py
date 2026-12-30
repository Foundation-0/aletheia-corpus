from t9 import *
import glob
def st(f):
    I,Y,d=load(f); x=diag(I,d,Y); K=x['K']; v,L,m,p,vn,Ln=Y[:6]
    qp=(1-Ln/K,vn/2/K,(Ln-vn/2)/K); n=I.n; i=np.cumsum(x['_ds']*x['_circ']); j=int(np.searchsorted(i,i[-1]/2))
    k=x['ithric']
    print('%-34s d=%.2e tw=%.3g area=%.4g len=%.3g cmax=%.3g ric=%.3g@th=%.3f ricA=%.3g | pole q=(%.3f %.3f %.3f) | where half the area is th=%.3f q=(%.3f %.3f %.3f) circ=%.3g ric=%.1e'%(f[5:-4],-d,x['tw'],x['area'],x['length'],x['cmax'],x['ric'],I.Th[k],x['ricloc'],qp[0][0],qp[1][0],qp[2][0],I.Th[j],qp[0][j],qp[1][j],qp[2][j],x['_circ'][j],x['_ric'][j]))
for f in sorted(glob.glob('dump_0.9_0.1_30_256*'),key=lambda f:float(f[:-4].split('_')[-1])): st(f)
for f in sorted(glob.glob('dump_0.2_0.9_100_384*'),key=lambda f:float(f[:-4].split('_')[-1])): st(f)
