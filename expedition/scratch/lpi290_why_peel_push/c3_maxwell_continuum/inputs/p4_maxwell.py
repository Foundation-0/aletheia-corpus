"""Three positive charges: q_k = mu_k r_k^3 at an equilibrium x. Minima region M: 9 det S > 2.
1) exact check of det identity; 2) float search for two minima / wrong-type cusps."""
from fractions import Fraction as Q
import random, math
random.seed(1)
def cross(a,b): return a[0]*b[1]-a[1]*b[0]
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def bary(x,A):
    D=cross(sub(A[1],A[0]),sub(A[2],A[0]))
    return [cross(sub(A[(k+1)%3],x),sub(A[(k+2)%3],x))/D for k in range(3)],D
bad=0
for _ in range(500):
    A=[(Q(random.randint(-9,9)),Q(random.randint(-9,9))) for _ in range(3)]
    if cross(sub(A[1],A[0]),sub(A[2],A[0]))==0: continue
    w=[Q(random.randint(1,9)) for _ in range(3)]; s=sum(w)
    x=tuple(sum(w[k]*A[k][j] for k in range(3))/s for j in range(2))
    mu,D=bary(x,A)   # D = 2*area
    r2=[sum(c*c for c in sub(x,A[k])) for k in range(3)]
    S=[[sum(mu[k]*sub(x,A[k])[i]*sub(x,A[k])[j]/r2[k] for k in range(3)) for j in range(2)] for i in range(2)]
    detS=S[0][0]*S[1][1]-S[0][1]**2
    power=sum(mu[k]*r2[k] for k in range(3))
    rhs=D*D*mu[0]*mu[1]*mu[2]*power/(r2[0]*r2[1]*r2[2])
    if detS!=rhs: bad+=1
print("exact identity failures",bad)
# float: for a triangle, x in M -> run Newton/gradient from several starts, count distinct minima
def grad_hess(x,A,q):
    gx=gy=hxx=hxy=hyy=0.
    for k in range(3):
        dx=x[0]-A[k][0];dy=x[1]-A[k][1];r2=dx*dx+dy*dy;r=math.sqrt(r2);c=q[k]/(r2*r)
        gx-=c*dx;gy-=c*dy;c3=3*c/r2
        hxx+=c3*dx*dx-c;hyy+=c3*dy*dy-c;hxy+=c3*dx*dy
    return gx,gy,hxx,hxy,hyy
def V(x,A,q): return sum(q[k]/math.hypot(x[0]-A[k][0],x[1]-A[k][1]) for k in range(3))
def descend(x,A,q):
    for it in range(400):
        gx,gy,a,b,c=grad_hess(x,A,q); g=math.hypot(gx,gy)
        if g<1e-13: break
        d=a*c-b*b
        if d>0 and a+c>0: sx=-(c*gx-b*gy)/d;sy=-(a*gy-b*gx)/d
        else: sx,sy=-gx/(g)*.05,-gy/(g)*.05
        t=1.;v0=V(x,A,q)
        while t>1e-14:
            y=(x[0]+t*sx,x[1]+t*sy)
            if min(math.hypot(y[0]-A[k][0],y[1]-A[k][1]) for k in range(3))>1e-9 and V(y,A,q)<=v0: break
            t/=2
        else: break
        x=y
    return x
two=0;tri=0;inM=0
for _ in range(1500):
    A=[(0.,0.),(1.,0.),(random.uniform(0,.5),10**random.uniform(-1.2,.0)*1.0)]
    if math.hypot(A[2][0]-1,A[2][1])>1: continue
    tri+=1
    pts=[]
    for _ in range(400):
        w=[random.expovariate(1) for _ in range(3)];s=sum(w);w=[t/s for t in w]
        x=(sum(w[k]*A[k][0] for k in range(3)),sum(w[k]*A[k][1] for k in range(3)))
        r=[math.hypot(x[0]-A[k][0],x[1]-A[k][1]) for k in range(3)]
        D=cross(sub(A[1],A[0]),sub(A[2],A[0]))
        dS=D*D*w[0]*w[1]*w[2]*sum(w[k]*r[k]**2 for k in range(3))/(r[0]*r[1]*r[2])**2
        if dS>2/9: pts.append((dS,x,w,r))
    random.shuffle(pts)
    for dS,x,w,r in pts[:6]:
        inM+=1; q=[w[k]*r[k]**3 for k in range(3)]
        mins=[x]
        for _,y,_,_ in pts[:12]:
            z=descend(y,A,q); g=grad_hess(z,A,q)
            if math.hypot(g[0],g[1])<1e-9*sum(q) or math.hypot(g[0],g[1])<1e-11:
                if g[2]*g[4]-g[3]**2>0 and z not in mins and all(math.hypot(z[0]-m[0],z[1]-m[1])>1e-5 for m in mins): mins.append(z)
        if len(mins)>1: two+=1; print("TWO MINIMA",A,q,mins)
print("triangles",tri,"charge triples with a planar minimum",inM,"with two minima",two)
