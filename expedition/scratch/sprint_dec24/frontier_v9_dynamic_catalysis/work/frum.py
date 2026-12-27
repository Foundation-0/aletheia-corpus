from sens import *
for sd in (0,):
    rs,rd,xs,xd=solve_case('Frumkin',.5,40,sd);print('Frumkin','stat',np.round(rs,5),'pulsed',np.round(rd,4),'x%.3g'%(rd[0]/rs[0]),np.round(xs,3),np.round(xd,2),'f=%.3g'%np.exp(-xd[-1]))
