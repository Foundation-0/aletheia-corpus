"""Is theta23 > 45 degrees a matter of the form?  The five numbers of K (or all six entries) are free and the datum is made sharper than it is."""
from fast import *
import fast, json
r=9.7892; E=env(r); P0=fast.s23pull; f=lambda q:chi2K(r,K5(q)); J=json.load(open(HERE+'kdata.json')); print('five numbers free, all data: sin^2 theta23 %.4f'%out(r,K5(np.array(J['all']['x'])),E)['p'][2])
fast.s23pull=lambda s:0.; y,b0=best(f,simple5(r),6); print('without this datum: chi2 %.1f at %.4f'%(b0,out(r,K5(y),E)['p'][2]))
fast.s23pull=lambda s:(s-.480)/.020; y,f0=best(f,simple5(r),6); print('pulled to 0.480(20): chi2 %.1f, sin^2 theta23 %.4f, numbers over simple'%(f0,out(r,K5(y),E)['p'][2]),np.round(y/simple5(r),3))
g=lambda q:chi2K(r,full(q)); z,g0=best(g,Kof(r)[IU],8); print('the same with six entries free: chi2 %.1f, sin^2 theta23 %.4f'%(g0,out(r,full(z),E)['p'][2]))
for s0 in(.53,.52,.51,.50,.48):
    fast.s23pull=lambda s:(s-s0)/.001; y,f0=best(f,simple5(r),6); s=out(r,K5(y),E)['p'][2]; print('held at %.3f: chi2 %.1f, that is %.0f more ; numbers over simple'%(s,f0-((s-s0)/.001)**2,f0-((s-s0)/.001)**2-b0),np.round(y/simple5(r),3))
