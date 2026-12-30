from zone import *
def loc(n,s,eps=None):
 e,A,B,C,b,c=params(n)
 L=c+s*e**2+(b-s*e)**2/(2-s)
 T=(1+3*e-10*e*e)/6+s*e**2+(b-s*e)**2/(1-s)
 E=C+e*L-T-(1-e)*L**2/(2*B)
 a=A+2*e
 # two meridians
 eps0=((n+4)/3-4*((5*n+32)/12)**3/(27*((n+2)/2)**2))/n
 if eps is None: eps=eps0
 return 4*e+s+eps,-2*s,a,-(B+L+2*eps*e),E+eps*e**2,eps
def locmax(n,s,Xmax=.15,Zmax=.21,eps=None):
 r,p,a,b,t,eps=loc(n,s,eps)
 X=np.linspace(0,Xmax,1501)
 z=X**2/(1+2*X/n)
 v1=X*(r*X+p)+z*(a+b*X+t*z)
 v2=X*(r*X+p)+Zmax*(a+b*X+t*Zmax)
 return -min(v1),X[v1.argmin()],min(v2)
if __name__=='__main__':
 for n in range(3,8):
    r=minimize(lambda x:-result(n,x[0],locmax(n,x[0])[0])[0],[.07])
    s=float(r.x[0])
    print(n,s,loc(n,s),locmax(n,s),result(n,s,locmax(n,s)[0]))
    for P,H,k,th in [(1.8,.12,.60,.16),(1.8,.04,.6,.25),(1.65,0,.69,.4),(1.5,0,.65,.47)]:
        optzone(n,s,P,H+1/n,k,th)
