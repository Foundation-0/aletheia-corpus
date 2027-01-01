"""Generate a proposed subsolution only. Verification is separate and exact."""
import numpy as np
from fractions import Fraction as F
import json
N=3600
g=F(-1,6);B=F(19,16);P=(F(1,2)+F(1,125))/B;c=F(2,3)
j=1/(2*(B-g))
xs=sorted({F(i,N) for i in range(-11*N//20,1+int(P*N))}|{P,1/(2*B),j,(P-c)/B,(c-P)/(2*B)})
x=np.array(list(map(float,xs)))
dx=np.diff(x)
def build():
 m=np.maximum(float(g)*x/2,np.minimum(float(B)*x/2-.25,0))
 hi=np.minimum(.5+float(B)*x/2,m+.75)
 mid=np.minimum(m+.5,hi)
 lo=2*m-1/3;ul=2*mid-1/3;ll=8/3-4*hi;uu=8/3-4*mid
 coords=[np.where(x<0.,0.,v) if i>=2 else v for i,v in enumerate([lo,ul,ll,uu])]
 def interp(y):
    z=np.minimum(y,float(P));ii=np.clip(np.searchsorted(x,z,side='right')-1,0,len(x)-2)
    w=z-x[ii]
    return ii,w,w*w/(2*dx[ii]),y-z
 pars=[interp(y) for y in coords]
 lam=.58064
 V=np.ones_like(x)
 for i in range(155):
    J=np.r_[0.,np.cumsum(.5*(V[1:]+V[:-1])*dx)]
    a,b,c1,d=[J[j]+w*V[j]+ww*(V[j+1]-V[j])+ex for j,w,ww,ex in pars]
    V=(.5*(b-a)+.25*(d-c1)-1.4e-6)/lam
 print(len(V),min(V),max(V),max(abs(np.diff(V)/dx)))
 return V
if __name__=='__main__':
 v=build()
 with open("table.json","w") as f:json.dump([[z.numerator,z.denominator,round(y*10**11)] for z,y in zip(xs,v)],f,separators=(',',':'))
