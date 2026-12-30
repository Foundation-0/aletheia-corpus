import math
from a0_test import I0num
def kappa(Q,X,n):
    d=math.sqrt(1-Q*Q); rho=1-d; c1=d/rho**3; Ec=c1*X; w=math.sqrt(2/(3*Ec)); lr=2*math.log(rho)
    r0=(3+math.sqrt(9-8*Q*Q))/4
    def EK(p): s=math.sin(w*p); return Ec*s*s, -math.sin(2*w*p)/(2*w)
    def f2(z,y):
        p=math.sinh(z); q2=Q*Q*math.exp(-2*(y[0]+lr)); E,K=EK(p); N=1/(1.5*y[1]**2+E/2+q2); c=math.cosh(z)
        return (N*(2*K/3-y[1])*c,(-K*N*y[1]+(1-1.5*E*N)/3-N*q2)*c)
    def f1(z,y):
        p=math.sinh(z); E,K=EK(p); R2=rho*rho*math.exp(y[0]); q2=Q*Q/R2/R2; V=2/R2-2*q2
        # 2K/3 + sqrt(2(E+V)/3), rationalised: (2/3)(V + E - (2/3)K^2)/(sum) ; E-(2/3)K^2 = E^2/Ec
        s=math.sqrt(2*(E+V)/3)
        return ((2/3)*(V+E*E/Ec)/(s-2*K/3)/(1.5*(s*s)+E/2+q2)*math.cosh(z),)
    def rk(f,z,y,h):
        a=f(z,y);b=f(z+h/2,[u+h/2*k for u,k in zip(y,a)]);c=f(z+h/2,[u+h/2*k for u,k in zip(y,b)]);e=f(z+h,[u+h*k for u,k in zip(y,c)])
        return [u+h/6*(p+2*q+2*r+s) for u,p,q,r,s in zip(y,a,b,c,e)]
    z1=math.asinh(1.3*(9*Ec*c1)**.25); h=z1/n
    y=[2*math.log(r0/rho),math.sqrt((2/r0**2-2*Q*Q/r0**4)/1.5)]; us=[]; two=True
    for i in range(n):
        y=rk(f2 if two else f1,i*h,y,h); us.append(y[0])
        if two:
            E,K=EK(math.sinh((i+1)*h))
            if y[1]<0 and 1.5*y[1]**2>.5*E: two=False; y=[y[0]]
        if len(us)>10 and us[-1]>us[-3]and us[-2]>us[-4]: break
    k=min(range(len(us)),key=lambda i:us[i]); Y=[us[k+j]-us[k] for j in(-2,-1,0,1,2)]
    a1=(Y[0]-8*Y[1]+8*Y[3]-Y[4])/12;a2=(-Y[0]+16*Y[1]-30*Y[2]+16*Y[3]-Y[4])/24;a3=(-Y[0]+2*Y[1]-2*Y[3]+Y[4])/12;a4=(Y[0]-4*Y[1]+6*Y[2]-4*Y[3]+Y[4])/24
    t=0.
    for _ in range(30): t-=(a1+2*a2*t+3*a3*t*t+4*a4*t**3)/(2*a2+6*a3*t+12*a4*t*t)
    m=us[k]+a1*t+a2*t*t+a3*t**3+a4*t**4; e=1/math.sqrt(X)
    return (m/(2/3*e)-1)/e
if __name__=="__main__":
    for Q in (.5,.9,2*math.sqrt(2)/3,.99):
        d=math.sqrt(1-Q*Q); c1=d/(1-d)**3; h1=c1*(3*d-1)/2
        C=-1/8+(2*d-1)/(8*d)+h1/(6*d*c1)*(1+math.log(3*c1))+I0num(Q)/(3*d*c1); S=(3*d-1)/(24*d)
        for X in (1e4,1e5,1e6,1e7,1e8):
            k=kappa(Q,X,20000);k2=kappa(Q,X,40000); p=C+S*math.log(X)
            print("%.4f %.0e kappa=%.7f conv %.0e pred=%.7f diff=%.2e diff/eps=%.3f"%(Q,X,k2,k2-k,p,k2-p,(k2-p)*math.sqrt(X)))
