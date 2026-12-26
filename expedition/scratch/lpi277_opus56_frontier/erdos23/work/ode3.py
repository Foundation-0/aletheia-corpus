import ode2
from ode2 import *
ode2.lams=[0]+[.01*1.35**i for i in range(24)]
x=2/7;F=1/49+1e-9;h=.0005;i=0
while x<.5:
    k=kmin(x,F); s=sqrt(2*x*x-x/2); g=(x-s)**2
    if i%6==0 or k is None: print('%.4f g=%.6f gamma=%.6f k=%s'%(x,F,g,k))
    if k is None: break
    if k==0 and x>.4: print('flat ok to end region',x,F);break
    F-=k*h;x+=h;i+=1
