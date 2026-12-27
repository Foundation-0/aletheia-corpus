from math import sin,cos
# dd=y-a d ; dy = a(D-a)d -(D-a) y + mD(u-Pe) ; dE=(Er - E - n*E*(E-V cos d)/X)/Te
def run(V=1.0,X=0.5,u=lambda d,y,E:1.2,Er=lambda d,y,E:1.05,D=5.,m=.5,n=.25,Te=.5,rho=.35,Imax=1.6,x0=(.5,1.25,1.0),H=8.,dt=1/1000,dl=0.0,full=False):
    a=D/2; d,y,E=x0; s=0; trig=None;t=0;J=0;Dm=d;Em=E;tl=None;Im=0;ym=(y,y)
    def f(d,y,E,s):
        Pe=(1-rho*s)*E*V*sin(d)/X
        return y-a*d, a*(D-a)*d-(D-a)*y+m*D*(u(d,y,E)-Pe), (Er(d,y,E)-E-n*E*(E-V*cos(d))/X)/Te, Pe
    N=int(H/dt)
    for i in range(N):
        I2=(E*E+V*V-2*E*V*cos(d))/X/X; Im=max(Im,I2**.5)
        if trig is None and I2>=Imax**2: trig=round(t,3)
        s=1 if trig is not None and t>=trig+dl else 0
        A=f(d,y,E,s); M=f(d+dt/2*A[0],y+dt/2*A[1],E+dt/2*A[2],s)
        d+=dt*M[0];y+=dt*M[1];E+=dt*M[2];J+=dt*M[3];t+=dt
        Dm=max(Dm,d);Em=min(Em,E);ym=(min(ym[0],y),max(ym[1],y))
        if d>1.5 and tl is None: tl=round(t,3)
        if d>4: break
    return dict(d=round(d,3),w=round(y-a*d,3),E=round(E,4),Pe=round((1-rho*s)*E*V*sin(d)/X,3),J=round(J,3),Dm=round(Dm,3),Em=round(Em,3),Im=round(Im,3),ym=[round(v,2) for v in ym],trig=trig,tl=tl)
if __name__=="__main__":
    for X in (.45,.5,.55,.6,.65,.7,.75,.8,.85,.9): print(X,run(X=X))
    print()
    for uu in (1.,1.2,1.4,1.5,1.6,1.7,1.8): print(uu,run(u=lambda *a:uu,Er=lambda *a:1.1))
