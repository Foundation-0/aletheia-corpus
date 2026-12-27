from math import exp,sqrt
J=1450.;G=.13;Tf=30.;Ta=25.;y0=.03
C1,C2=8.,16.;W1,W2=1.,2.;KP=60.;PR=200.;KV=.05
U1,U2=.012,.018
kf0=1.79e4;th1=10475.;th2=23871.
def yk(m,yin,T,P,aW,i,S):
    TK=T+273.15
    e=exp(th1*(1/723.15-1/TK)); g=exp(th2*(1/723.15-1/TK))
    # kr scale 1 at ref ; kf*g = kr*Kp2*27/256
    kr=S*g; kf=S*e*7.7e-5*27/256
    lo,hi=1e-6,.6
    for _ in range(45):
        y=(lo+hi)/2;s=1-i-y
        if s<=0: hi=y;continue
        r=(kf*P*P*s**4-kr*y*y)/(y*sqrt(P*s**3))
        if m*(y-yin)-aW*r>=0: hi=y
        else: lo=y
    return y
class Mod:
    def __init__(s,a=1.,i=.08,phi=1.,S=.5,eps=.90):
        s.a,s.i,s.phi,s.S,s.eps=a,i,phi,S,eps
    def f(s,x,L,m,q,b=None,Tset=None):
        T1,T2,P=x
        m1=m*(1-q);mq=m*q
        e=s.eps*s.phi
        if Tset is None: Tin=Tf+e*(1-b)*(T2-Tf)
        else: Tin=min(Tset,Tf+e*(T2-Tf))
        y1=yk(m1,y0,T1,P,s.a*W1,s.i,s.S)
        yi=(1-q)*y1+q*y0
        y2=yk(m,yi,T2,P,s.a*W2,s.i,s.S)
        d1=(m1*(Tin-T1)+J*m1*(y1-y0)-U1*(T1-Ta))/C1
        d2=(m1*T1+mq*Tf-m*T2+J*m*(y2-yi)-U2*(T2-Ta))/C2
        dP=KP*(L*G-m*(y2-y0)-KV*max(0,P-PR))
        return (d1,d2,dP),(Tin,y1,y2)
    def run(s,x,ctl,T,h=.05,pr=0):
        t=0;n=0;tr=[]
        while t<T:
            u=ctl(t);k,_=s.f(x,*u[:3],**u[3]);
            x2=[x[j]+h*k[j]/2 for j in range(3)]
            k,o=s.f(x2,*u[:3],**u[3]);x=[max(1e-3,x[j]+h*k[j]) if j==2 else x[j]+h*k[j] for j in range(3)]
            t+=h;n+=1;tr.append((t,*x,o[0]))
            if pr and n%pr==0: print(round(t,1),[round(z,1) for z in x],round(o[0],1),[round(z,3) for z in o[1:]])
        return x,tr
