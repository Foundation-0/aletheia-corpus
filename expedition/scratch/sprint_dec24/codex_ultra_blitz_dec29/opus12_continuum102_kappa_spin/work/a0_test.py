"""a=0: closed-form C(Q) candidate vs direct integration of the exact ODE."""
import math
def ode_u(Q,X,n=40000):
    # y = u = ln(R^2/rho^2); exact du/dphi, integrated in z=asinh(phi) w/ RK4 + Richardson
    d=math.sqrt(1-Q*Q); rho=1-d; c1=d/rho**3; Ec=c1*X; w=math.sqrt(2/(3*Ec))
    r0=(3+math.sqrt(9-8*Q*Q))/4
    def f(z,u):
        p=math.sinh(z); s=math.sin(w*p); E=Ec*s*s; K=-math.sin(2*w*p)/(2*w)
        R2=rho*rho*math.exp(u); q2=Q*Q/R2/R2
        V=2/R2-2*q2
        return ((-1)*( -math.sqrt(2*(E+V)/3) )*(-1) - 2*K/3*(-1))*0 if False else (2*K/3+math.sqrt(2*(E+V)/3))/(1.5*E+V+q2)*math.cosh(z)*1.0
    return f,Ec,c1,rho,r0,d
def run(Q,X,n):
    f,Ec,c1,rho,r0,d=ode_u(Q,X)
    z1=math.asinh(1.6*(9*Ec*c1)**.25); h=z1/n
    u=2*math.log(r0/rho); z=0.; us=[u]
    # sigma sign: at K=0 start, area shrinks => ds negative branch
    for i in range(n):
        k1=f(z,u);k2=f(z+h/2,u+h/2*k1);k3=f(z+h/2,u+h/2*k2);k4=f(z+h,u+h*k3)
        u+=h/6*(k1+2*k2+2*k3+k4); z=(i+1)*h; us.append(u)
        if len(us)>10 and us[-1]>us[-3] and us[-2]>us[-4]: break
    k=min(range(len(us)),key=lambda i:us[i])
    # 5pt min
    y=[us[k+j]-us[k] for j in (-2,-1,0,1,2)]
    a1=(y[0]-8*y[1]+8*y[3]-y[4])/12; a2=(-y[0]+16*y[1]-30*y[2]+16*y[3]-y[4])/24
    a3=(-y[0]+2*y[1]-2*y[3]+y[4])/12; a4=(y[0]-4*y[1]+6*y[2]-4*y[3]+y[4])/24
    t=0.
    for _ in range(30): t-=(a1+2*a2*t+3*a3*t*t+4*a4*t**3)/(2*a2+6*a3*t+12*a4*t*t)
    m=us[k]+a1*t+a2*t*t+a3*t**3+a4*t**4
    e=1/math.sqrt(X)
    return (m/(2/3*e)-1)/e
def I0num(Q,n=4000):
    d=math.sqrt(1-Q*Q); rm=1-d; rp=1+d; r0=(3+math.sqrt(9-8*Q*Q))/4; c1=d/rm**3; h1=c1*(3*d-1)/2
    # integral in r with substitution near r-: r=rm+(r0-rm)*t^2... subtract singular parts numerically
    def g(r):
        D=(rp-r)*(r-rm); P=3*r-2*r*r-Q*Q
        return -P*P*(r*(3-4*r)*D-2*P*D-r*P*(1-r))/(r**6*D*D)   # -(phi^2 V) dphi/dr
    def phi(r):
        D=(rp-r)*(r-rm); return (3*r-2*r*r-Q*Q)/(r*r*math.sqrt(D))
    # extrapolate limit
    out=[]
    for del_ in (1e-3,5e-4,2.5e-4):
        a=math.log(del_*rm); b=math.log(r0-rm); N=n; s=0; hh=(b-a)/N
        for i in range(N+1):
            y=a+i*hh; r=rm+math.exp(y); wgt=1 if i in(0,N) else (4 if i%2 else 2)
            s+=wgt*g(r)*math.exp(y)
        s*=hh/3; p=phi(rm+del_*rm); out.append(s-d*p*p/2-h1*math.log(p))
    e1=[2*out[1]-out[0],2*out[2]-out[1]]
    return (4*e1[1]-e1[0])/3
if __name__=="__main__":
  for Q in (.5,.9,.99):
      d=math.sqrt(1-Q*Q); c1=d/(1-d)**3; h1=c1*(3*d-1)/2
      I0=I0num(Q)
      C=-1/8+(2*d-1)/(8*d)+h1/(6*d*c1)*(1+math.log(3*c1))+I0/(3*d*c1)
      S=(3*d-1)/(24*d)
      print(Q,"C=",C)
      for X in (1e4,1e5,1e6,1e7,1e8):
          k=run(Q,X,40000)
          print("   %.0e kappa=%.6f pred=%.6f diff=%.2e"%(X,k,C+S*math.log(X),k-C-S*math.log(X)))
  