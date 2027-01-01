"""Computed values brought to where the tables of data quote them: pole mass of the top, m_b(m_b), m_c(m_c), 2 GeV for u, d, s, pole masses of leptons, alpha at rest, sin^2 and alpha_s at M_Z."""
from fit import *
KEY=dict(t='Mt',b='mb',tau='mtau',c='mc',s='ms',u='mu',d='md'); LEP=dict(mu=.1056583755,e=.51099895069e-3)
def lowmass(P):
    ex=extra(P['z']); L=P['L']; d=np.log(P['m']/P['y']); J=np.zeros((9,9))
    for j,n in enumerate(RN.NM):
        if n in KEY: h=.002; k=KEY[n]; J[:,j]=(np.log(RN.measured(L,**{k:RN.INP[k]*(1+h)},**ex))-np.log(P['y']))/math.log(1+h)
        else: J[j,j]=1
    x=np.linalg.solve(J,d); return {n:(RN.INP[KEY[n]] if n in KEY else LEP[n])*math.exp(q) for n,q in zip(RN.NM,x)}
def lowforce(P):
    a=P['z']['inv']; al=a[0]+a[1]; m=MEASF; da=al-(m[0]+m[1]); s2=a[1]/al; s2m=m[1]/(m[0]+m[1]); als=1/a[2]; alsm=1/m[2]
    # alpha at rest: running below 173 GeV as measured ; sin^2 and alpha_s at M_Z: shift carried down
    b=7.667/(2*PI); az=lambda x:1/(1/x-b*math.log(173.1/91.19)); r=(az(als)/az(alsm)); return dict(alpha0=137.035999+da,s2Z=.23122*s2/s2m,asZ=.1180*r)
if __name__=='__main__':
    P=predict(RSTAR); m=lowmass(P); f=lowforce(P); ref={n:(RN.INP[KEY[n]] if n in KEY else LEP[n]) for n in RN.NM}
    for n in RN.NM: print('%-4s %.5g  (%.5g)  %+.2f %%'%(n,m[n],ref[n],100*(m[n]/ref[n]-1)))
    print(f); print('m_s/m_d %.2f (19.77) m_u/m_d %.3f (.460)'%(m['s']/m['d'],m['u']/m['d'])); print('Mt from above (not the rule v/2): y_t %.4f'%P['z']['yt'])
