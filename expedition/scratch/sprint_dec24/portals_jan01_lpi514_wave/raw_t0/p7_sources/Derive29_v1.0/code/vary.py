"""How much do the three forces move with what is assumed about the steps?  (one number, step 9.78638)"""
from model import *
z0=scales(RSTAR); a0=z0['inv']
def s(nm,**k): z=scales(RSTAR,**k); a=z['inv']; print('%-52s 1/alpha_Y,2,3 %7.2f %6.2f %5.2f  shift %+.2f %+.2f %+.2f | log vR %.3f f %.3f y_t %.4f'%(nm,*a,*(a-a0),math.log10(z['vR']),z['f2'],z['yt']))
print('measured %52.2f %6.2f %5.2f'%tuple(MEASF)); s('as used')
s('dark doublet 535 GeV',md=535.); s('dark doublet 2140 GeV',md=2140.); s('six vectors at M, not 2 M',six=1.); s('no constants at M and v_R',const=False); s('no Yukawa part in two loops',yukawa=False)
s('heavy mass m0 x 1.1',m0=z0['m0']*1.1,x=z0['x']*1.1); s('m0/vR = 2.84 (x 1.1) with the same m0',x=z0['x']*1.1); s('coupling 1/24.0',aUi=24.0); s('twist +1 %',k=z0['k']*1.01)
