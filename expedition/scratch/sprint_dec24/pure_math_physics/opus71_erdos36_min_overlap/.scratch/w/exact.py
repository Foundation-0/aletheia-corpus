from fractions import Fraction as Q
FP=80; ONE=1<<FP          # fixed point for trigonometric tables
R=13                      # finest dyadic level for x: x=j/2^R
def pi_fp(bits):
    """floor-ish pi*2^bits by Machin with an error below 2^-(bits-8)."""
    g=bits+16;o=1<<g
    def at(k):
        t=o//k;s=t;n=1;q=k*k;sg=-1
        while t:
            t//=q;n+=2;s+=sg*(t//n);sg=-sg
        return s
    return (16*at(5)-4*at(239))>>16
PI=pi_fp(FP+20)
def build_table():
    """T[i]=round(cos(pi i/2^(R+1))*2^FP), |error|<=4 units, 0<=i<2^(R+2)"""
    n=1<<(R+1);G=FP+20;o=1<<G;half=n//2;c=[0]*(half+1)
    # first octant by Taylor for sin and cos
    q=n//4
    for i in range(q+1):
        x=PI*i//n;x2=x*x>>G
        t=o;s=o;k=0
        while t:
            t=-(t*x2>>G)//((k+1)*(k+2));k+=2;s+=t
            if -2<t<2:break
        c[i]=s>>20
        t=x;s=x;k=1
        while t:
            t=-(t*x2>>G)//((k+1)*(k+2));k+=2;s+=t
            if -2<t<2:break
        c[half-i]=s>>20
    full=[0]*(4*half)
    for i in range(half+1):
        full[i]=c[i];full[n-i]=-c[i];full[n+i]=-c[i];full[(2*n-i)%(2*n)]=c[i]
    return full
T=build_table()
MASK=len(T)-1;QUART=len(T)//4
C=30;CS=1<<C   # certificate coefficients are integers / 2^C
def pos_int(co,lin,quad,const,p,q,ms,lo,hi):
    """rigorous upper bound (Fraction) of int_lo^hi (F)_+ , F=const+lin x+quad x^2+sum p cos(pi m x/2)+q sin ;
    all coefficients integers over 2^co. lo,hi integers."""
    # evaluation error: tables off by 4 units, sum |p|+|q|<2^(co+20)
    act=[(m,a,b) for m,a,b in zip(ms,p,q) if a or b]
    S1=sum(abs(a)+abs(b) for _,a,b in act)
    if S1>>(co+16):raise ValueError("coefficients too large")
    D2=2*abs(quad)+sum((abs(a)+abs(b))*m*m*24675//10000+1 for m,a,b in act)   # /2^co
    sh=FP;eta=(4*S1>>0)+1        # in units 2^-(co+FP)
    U=co+FP
    Rn=1<<R
    def val(j):
        s=(const<<FP)+((lin*j)<<(FP-R))+((quad*j*j)<<(FP-2*R));k=2*0
        for m,a,b in act:
            i=m*j
            s+=a*T[i&MASK]+b*T[(i-QUART)&MASK]
        return s
    def prim(j):
        # antiderivative at j/2^R; returned as numerator over 2^U * and 1/pi part separately
        x=Q(j,Rn);r=x*(const+x*(Q(lin,2)+x*Q(quad,3)))*ONE
        t=0;e=0
        # sum p sin(xi x)/xi - q cos(xi x)/xi, 1/xi=2/(pi m)
        t=Q(0)
        num=0
        for m,a,b in act:
            i=m*j
            num+=(a*T[(i-QUART)&MASK]-b*T[i&MASK])*(L//m)
        return r,num
    L=1
    from math import gcd
    for m,_,_ in act:L=L*m//gcd(L,m)
    polyacc=Q(0);piacc=0;npr=0;amb=0
    h0=1<<(R-4)
    stack=[]
    j=lo*Rn;vj=val(j)
    cells=[]
    while j<hi*Rn:
        k=j+h0;vk=val(k);cells.append((j,k,vj,vk));j=k;vj=vk
    run=None;runs=[]
    cells.reverse()
    while cells:
        a,b,va,vb=cells.pop();h=b-a
        e=((D2*h*h)<<(FP-2*R))//8+1+eta
        if min(va,vb)>=e:
            if run is not None and run[1]==a:run[1]=b
            else:
                if run:runs.append(run)
                run=[a,b]
        elif max(va,vb)+e<=0:pass
        elif h>1:
            c=(a+b)//2;vc=val(c);cells.append((c,b,vc,vb));cells.append((a,c,va,vc))
        else:amb+=max(va+e,0)+max(vb+e,0)
    if run:runs.append(run)
    for a,b in runs:
        r1,n1=prim(a);r2,n2=prim(b);polyacc+=r2-r1;piacc+=n2-n1;npr+=2
    # 2/(pi L) * piacc/2^U : enclose 1/pi
    lo_pi=Q(PI-2**12,1<<(FP+20));hi_pi=Q(PI+2**12,1<<(FP+20))
    term=Q(2*piacc,L);term=max(term/lo_pi,term/hi_pi)
    err=Q(4*S1*npr)   # table errors in prim (1/xi<1)
    return (polyacc+term+err+Q(amb,2*Rn))/(1<<U)
def cert_value(ce,ms,Sset,Om):
    """exact lower bound V for certificate with integer data. ce: dict of ints /2^C"""
    u0,u1,u2,lam=ce["u"];p=ce["p"];q=ce["q"];z=ce["z"];g=ce["g"];c=ce["c"]
    I=pos_int(C,u1,u2,u0,p,q,ms,-2,2)
    # Phi coefficients over 2^(2C): s_m = (4/(pi m)) sin(pi m/2)
    ca=[];sb=[];K0=(u0<<C)+Q(2*(u2<<C),3);err=0
    idx={m:i for i,m in enumerate(Sset)}
    inv=((1<<(2*(FP+20)))//PI)   # 1/pi * 2^(FP+20)
    for i,m in enumerate(ms):
        s=0 if m%2==0 else (1 if m%4==1 else -1)
        a=b=0
        if s:
            a=s*4*p[i]*inv//m>>(FP+20-C);b=-(s*4*q[i]*inv//m>>(FP+20-C));err+=2
        if m in idx:z0,z1=c[1+2*idx[m]],c[2+2*idx[m]]
        else:
            z0,z1=z[i]
            if p[i]>0:raise ValueError("positive multiplier outside S")
        a-=2*p[i]*z0;b-=2*p[i]*z1;K0+=Q(p[i]*(z0*z0+z1*z1),CS)
        if m in idx:
            a+=g[1+2*idx[m]]<<C;b+=g[2+2*idx[m]]<<C
        ca.append(-a);sb.append(-b)
    e=(-2*u1<<C)+4*u2*c[0]+(g[0]<<C);K0-=Q(2*u2*c[0]*c[0],CS)
    K0-=sum(x*y for x,y in zip(g,c))
    J=pos_int(2*C,-e,0,(lam<<C)+err,ca,sb,ms,-1,1)
    return (K0+(lam<<C))/(1<<(2*C))-J-Om*I,I
def scale(cert,ms,S):
    r=lambda x:int(round(float(x)*CS))
    p=[r(x) for x in cert["p"]]
    p=[min(a,0) if m not in S else a for a,m in zip(p,ms)]
    return dict(u=[r(cert["u0"]),r(cert["u1"]),r(cert["u2"]),r(cert["lam"])],p=p,q=[r(x) for x in cert["q"]],z=[[0,0] if m in S else [r(a),r(b)] for (a,b),m in zip(cert["z"],ms)],g=[r(x) for x in cert["g"]],c=[r(x) for x in cert["c"]])
if __name__=="__main__":
    import pickle,sys,time
    d=pickle.load(open(sys.argv[1],"rb"));ms=d["fr"];S=d["S"];Om=Q(str(d["Om"]))
    used=sorted({l[2] for l in d["leaves"]});print("used certs",len(used))
    t=time.time();w=0
    for j in used[:int(sys.argv[2])]:
        ce=scale(d["certs"][j],ms,S);V,I=cert_value(ce,ms,S,Om);dv=float(V)-d["certs"][j]["V"];w=min(w,dv)
        if j<used[8]:print(j,float(V),d["certs"][j]["V"],"diff %.2e"%dv,"I",float(I))
    print("worst diff",w,"time/cert",(time.time()-t)/min(len(used),int(sys.argv[2])))
