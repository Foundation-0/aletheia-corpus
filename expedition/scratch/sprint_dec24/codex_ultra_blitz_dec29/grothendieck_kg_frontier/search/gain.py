from meridian import *
from scipy.special import beta
def result(n,s,slack=None):
 d=n+1;e,A,B,C,b,c=params(n)
 mu=2/n/beta(.5,n/2)
 cc=(d+1)*(d+3)/(3*(d+5)-6*s)
 Q=(1-3*cc/(d+2))/d
 gain=6*cc/d/(d+2)/(d+4)
 L=mu**2*(1-cc*(3*d+1)/(d+1)**2)
 if slack is None:slack=s*s/(4*e+.29+s)
 R=L+mu**2*2/(n+6-2*s)*slack
 return Q/R,1-np.sqrt((R-gain)/(Q-gain)/(d*mu**2)),L,R,Q
if __name__=='__main__':
 for n in range(3,8):
    r=minimize(lambda x:-result(n,x[0])[0],[.03])
    print(n, r.x[0], result(n,r.x[0]),'base',result(n,0)[0])
