from scout import *
def pk(G,h,Q,P,Ta,eA,N=4,tend=2e4,T0=None):
    T=[T0 or Ta+P/h]*N; T[0]+=Q/C; z=[[1.]*4]+[[0.]*4 for _ in range(N-1)]
    t=0;m=T[1];
    while t<tend:
        d=[];
        for j in range(N):
            q=0;dz=[]
            for i,(n,A,E,H) in enumerate(RX):
                r=k(A,E,T[j])*(1-z[j][i]) if j else 0; dz.append(r); q+=H*r
            fl=(G*(T[j-1]-T[j]) if j else 0)+(G*(T[j+1]-T[j]) if j<N-1 else 0)
            d.append(((q+P+fl-h*(T[j]-Ta)-eA*sig*(T[j]**4-Ta**4))/C,dz))
        hh=min(2.,.1/max(abs(x[0]) for x in d))
        for j in range(N):
            T[j]+=hh*d[j][0]; z[j]=[a+hh*b for a,b in zip(z[j],d[j][1])]
        t+=hh; m=max(m,T[1])
        if T[1]>523: return ("RUN",round(t),[round(x,1) for x in T],[round(x,3) for x in z[1]])
    return ("ok",round(m,1),[round(x,1) for x in T])
for h in (1.,1.5,2.,3.):
    for G in (.15,.3,.6,1,1.5,2,4,8):
        print(h,G,pk(G,h,2.4e6,0,293.15,.002,T0=298.15),pk(G,h,3.6e6,20,308.15,.002))
    # supersolution style bound
    for G in (.15,.3,.45,.6,.8,1.):
        y=[3.6e6/C,0,0,0];Y=y[:];t=0
        while t<3e4:
            d=[((G*y[j-1] if j else 0)+(G*y[j+1] if j<3 else 0)-h*y[j])/C for j in range(4)]
            y=[a+5*b for a,b in zip(y,d)];Y=[max(a,b) for a,b in zip(Y,y)];t+=5
        print("  bound",h,G,[round(v,1) for v in Y], "T2<=",308.15+20/(h-2*G)+Y[1] if h>2*G else None)
