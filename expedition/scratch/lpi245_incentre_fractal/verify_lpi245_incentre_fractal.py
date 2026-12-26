"""LPI-245. Exact integer, rational, algebraic and outward-rounded oracles."""
import os
os.environ.update(CUDA_VISIBLE_DEVICES="",OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1")
import json, math, itertools as it, time, sys
from fractions import Fraction as Q
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sympy as s
import numpy as np
from scipy.spatial import ConvexHull,cKDTree
from scipy.linalg import cho_factor,cho_solve

def check(ok,msg):
    if not ok:
        raise ArithmeticError(msg)

out={"WEIGHTS":0}
q=s.sqrt(2)
t=2-q
x=s.Symbol("x")
h=s.sqrt(1+(1-t)**2)
check(s.expand(q*t-2*(1-t))==0 and s.expand((q+1)*(1-t))==1,"dot")
coords=[(t+h)/(1+h),t*(1+q)/(2+h),t/(2+h)]
poly=[s.minpoly(v,x) for v in coords]
check(poly==[x**4-8*x**3+12*x*x-4,2*x**4-8*x**3+8*x*x-1,
             2*x**4+8*x**3-16*x*x+8*x-1],"quartics")
check(s.simplify(h**2-(t*s.sqrt(2+q))**2)==0,"field")
out["coordinates"]={"x_axis_x_side_y_side":coords,"polys":poly}
def circum(A,B,C):
    M=s.Matrix([list((B-A).T),list((C-A).T)])
    return M.inv()*s.Matrix([B.dot(B)-A.dot(A),C.dot(C)-A.dot(A)])/2
O=s.zeros(2,1)
B=s.Matrix([1,1])
C=s.Matrix([1,-1])
J=s.Matrix([t,0])
check(circum(O,B,C)==s.Matrix([1,0]) and circum(J,B,C)[0]>1,"outside")
U=s.Matrix([2,0])
V=s.Matrix([1,s.sqrt(3)])
W=circum(O,U,V)
check(W==(U+V)/3 and circum(O,U,W)[1]<0,"acute")
out["circum"]=[list(circum(*z)) for z in [(O,B,C),(J,B,C),(O,U,V),(O,U,W)]]
def periodic():
    rows={}
    for L in range(1,9):
        M=2**L-1
        orbits=[]
        for w in it.product(range(3),repeat=L):
            rot=[w[i:]+w[:i] for i in range(L)]
            def weights(u):
                return tuple(sum(1<<j for j,a in enumerate(u) if i==a) for i in range(3))
            b=weights(w)
            v=list(b)
            for i in w:
                v[i]+=M
                check(all(a%2==0 for a in v),"period denominator")
                v=[a//2 for a in v]
            check(tuple(v)==b and sum(v)==M,"period")
            if w==min(rot) and rot.count(w)==1:
                lo=min(min(weights(u)) for u in rot)
                orbits.append(("".join(str(a+1) for a in w),b,lo))
        check(len(orbits)*L==3**L-sum(j*rows[j]["n"] for j in rows if L%j==0),"primitive")
        rows[L]=dict(n=len(orbits),den=M,orbits=orbits,
                     best_floor=Q(max(z[2] for z in orbits),M),
                     best_phase=Q(max(min(z[1]) for z in orbits),M))
    check(max(r["best_floor"] for r in rows.values())==Q(1,7),"cycle")
    return rows
out["periodic"]=periodic()

# Nonnegative interval endpoints in units of 10^-52. No floating arithmetic.
P=10**52
class Iv:
    __slots__=("a","b")
    def __init__(self,a,b=None):
        self.a,self.b=(a*P,a*P) if b is None else (a,b)
        check(0<=self.a<=self.b,"interval")
    def __add__(self,z):
        return Iv(self.a+z.a,self.b+z.b)
    def __sub__(self,z):
        return Iv(self.a-z.b,self.b-z.a)
    def __mul__(self,z):
        return Iv(self.a*z.a//P,-(-self.b*z.b//P))
    def __truediv__(self,z):
        return Iv(self.a*P//z.b,-(-self.b*P//z.a))
    def sqrt(self):
        return Iv(math.isqrt(self.a*P),math.isqrt(self.b*P)+1)
    def show(self):
        scale=10**14
        a,b=self.a*scale//P,-(-self.b*scale//P)
        check(b-a<=2,"wide interval")
        def fmt(i):
            return f"{i//scale}.{i%scale:014d}"
        return [fmt(a),fmt(b)]
zero,one,two=map(Iv,range(3))
@lru_cache(None)
def sn(i,n):
    # sin(pi*i/n), n a power of two
    if i>n//2:
        return sn(n-i,n)
    if i==0:
        return zero
    if i*2==n:
        return one
    c=sn(abs(n//4-i),n//2)
    return (((one-c) if 4*i<=n else (one+c))/two).sqrt()

pairs=[(1,2),(2,0),(0,1)]
def children(a,n):
    for i in range(3):
        z=list(a)
        z[i]+=n
        yield tuple(z)
def split(a,n,side):
    # parent side i opposite slot i, child i retains that side
    S=[sn(j,n) for j in a]
    scale=side[0]/S[0]
    d=[scale*two*sn(a[j],2*n)*sn(a[k],2*n) for j,k in pairs]
    return S,d
def bfs():
    level=[((2,1,1),one,[one,one/two.sqrt(),one/two.sqrt()])]
    ink=Iv(4)+Iv(4)/two.sqrt()
    rows=[]
    for k in range(11):
        n=4<<k
        hist=Counter()
        classes=Counter()
        joint={}
        masses={}
        nxt=[]
        mean=zero
        per=zero
        for a,m,side in level:
            key=tuple(sorted(a))
            classes[key]+=1
            joint[key]=joint.get(key,zero)+m
            j=key[0]
            hist[j]+=1
            masses[j]=masses.get(j,zero)+m
            mean=mean+m*Iv(j)/Iv(n)
            per=per+sum(side,zero)
            if k<10:
                S,d=split(a,n,side)
                for i,b in enumerate(children(a,n)):
                    u=d.copy()
                    u[i]=side[i]
                    # side opposite retained j joins I to k
                    j,l=pairs[i]
                    u[j],u[l]=u[l],u[j]
                    nxt.append((b,m*(S[i]/sum(S,zero)),u))
        tot=sum(masses.values(),zero)
        check(tot.a<=P<=tot.b and len(level)==3**k,"mass")
        check(len(classes)==(3**k+1)//2,"spectrum")
        if k==1:
            check(classes=={(1,1,6):1,(1,2,5):2},"pairing")
        ink=two*per+two
        row=dict(k=k,den=n,classes=len(classes),ink=ink.show(),
                 count_mean=Q(sum(j*v for j,v in hist.items()),n*3**k),area_mean=mean.show(),
                 min_hist={j:[hist[j],v.show()] for j,v in sorted(masses.items())},
                 count_ge_1_8=Q(sum(v for j,v in hist.items() if 8*j>=n),3**k),
                 area_ge_1_8=sum((v for j,v in masses.items() if 8*j>=n),zero).show())
        check(all(v in (1,2) for v in classes.values()),"symmetry")
        row["joint_sorted_numerators_count_area"]=[[*key,classes[key],*v.show()] for key,v in sorted(joint.items())]
        rows.append(row)
        level=nxt
    return rows
out["spectrum"]=bfs()

def monte():
    rng=np.random.default_rng(245)
    res={}
    for mode in ["area","count"]:
        A=np.tile([.5,.25,.25],(100000,1))
        rows=[]
        for k in range(1,21):
            p=np.sin(np.pi*A) if mode=="area" else np.ones_like(A)
            i=(rng.random((len(A),1))*p.sum(1)[:,None]>p.cumsum(1)).sum(1)
            A[np.arange(len(A)),i]+=1
            A*=.5
            m=A.min(1)
            rows.append([k,float(m.mean()),float((m>=.125).mean()),float((A.max(1)>.99).mean())])
        check(abs(rows[9][1]-float(out["spectrum"][10]["area_mean"][0] if mode=="area" else out["spectrum"][10]["count_mean"]))<.001,"MC")
        res[mode]=rows
    return res
out["MC"]=monte()

def inv_extra(k,mode,a=(2,1,1),n=4,side=None,V=((0,0),(1,1),(1,-1)),D=2):
    if not k:
        return [zero]*3
    if mode=="I":
        _,d=split(a,n,side or [one,one/two.sqrt(),one/two.sqrt()])
    else:
        g=[sum(z) for z in zip(*V)]
        d=[Iv(sum((3*u-v)**2 for u,v in zip(w,g))).sqrt()/Iv(3*D) for w in V]
    c=[one/u for u in d]
    b=[zero]*3
    for i,A in enumerate(children(a,n)):
        W=[tuple(3*v for v in w) for w in V]
        if mode=="G":
            W[i]=g
        j,l=pairs[i]
        u=d.copy()
        u[j],u[l]=u[l],u[j]
        if mode=="I":
            u[i]=(side or [one,one/two.sqrt(),one/two.sqrt()])[i]
        f=inv_extra(k-1,mode,A,2*n,u,W,D*3)
        b[i]=f[i]
        c[l]=c[l]+f[j]
        c[j]=c[j]+f[l]
    return [b[i]+c[j]*c[l]/sum(c,zero) for i,(j,l) in enumerate(pairs)]

def graph(k):
    faces=[(4,i,(i+1)%4) for i in range(4)]
    edges={tuple(sorted(p)) for f in faces for p in it.combinations(f,2)}
    parents={}
    for _ in range(k):
        new=[]
        for f in faces:
            u=5+len(parents)
            parents[u]=f
            for i in f:
                edges.add((i,u))
            new.extend((u,i,j) for i,j in it.combinations(f,2))
        faces=new
    N=len(parents)+5
    check((N,len(edges),len(faces))==(2*3**k+3,6*3**k+2,4*3**k),"disk")
    return N,edges,parents

def factor(N,edges,parents):
    # Dirichlet corners 0..3, with grounded edges kept in pivot sums
    c={e:1 for e in edges}
    fac=[]
    for u,f in reversed(parents.items()):
        v=[c.pop((i,u)) for i in f]
        p=sum(v)
        w=[Q(z,p) for z in v]
        fac.append((u,f,p,w))
        for i,j in pairs:
            e=tuple(sorted([f[i],f[j]]))
            c[e]+=v[i]*w[j]
    return fac,c

def solve(N,fac,c,rhs):
    b=list(rhs)
    for u,f,p,w in fac:
        for i,z in zip(f,w):
            b[i]+=b[u]*z
    y=[Q(0)]*N
    y[4]=Q(b[4],sum(c[i,4] for i in range(4)))
    for u,f,p,w in reversed(fac):
        y[u]=Q(b[u],p)+sum(y[i]*z for i,z in zip(f,w))
    return y

def metric(k):
    # Eliminate to level 1. Every edge except the outer rim is interior.
    N,E,_=graph(1)
    r=Q(5,3)**(k-1)
    L=s.zeros(N)
    for i,j in E:
        c=r if j>=4 else (1+r)/2
        L[i,i]+=c
        L[j,j]+=c
        L[i,j]=L[j,i]=-c
    H=L[1:,1:].inv()
    def h(i,j):
        return H[i-1,j-1] if i*j else 0
    R=s.Matrix(N,N,lambda i,j:h(i,i)+h(j,j)-2*h(i,j))
    def gram(root,leaves):
        return s.Matrix(3,3,lambda i,j:(R[root,leaves[i]]**2+R[root,leaves[j]]**2-R[leaves[i],leaves[j]]**2)/2)
    vals=[(sum(gram(i,js)),(i,)+js) for i in range(N) for js in it.combinations([j for j in range(N) if j!=i],3)]
    def ring(i):
        a,b=R[i,i+1],R[i,i+2]
        return [a,b,b/a,b-a]
    return dict(R=R.tolist(),corners=ring(0),dots=ring(5),minimum=min(vals),negative=sum(int(bool(z<0)) for z,_ in vals),
                hub_three_dots=sum(gram(4,[5,6,7])))
def electrical():
    rows=[]
    for k in range(6):
        N,E,F=graph(k)
        fac,c=factor(N,E,F)
        a=Q(5,3)**k
        check(all(v==(a if j==4 else (1+a)/2) for (i,j),v in c.items()),"Kron")
        deg=Counter(u for e in E for u in e)
        rownorm=max(deg[i]+sum(i in e and min(e)>=4 for e in E) for i in range(4,N))
        for rhs in [[1]*N,list(range(N))]:
            y=solve(N,fac,c,rhs)
            residual=[-z for z in rhs]
            for u,v in E:
                residual[u]+=y[u]-y[v]
                residual[v]+=y[v]-y[u]
            check(not any(residual[4:]),"exact solve")
            if rhs[0]:
                cond=rownorm*max(y)
        b=(1+a)/2
        row=dict(k=k,unknowns=N-4,unit_LR=2*b+a,unit_diag=b+a/2,
                 unit_adj_R=1/(2*b+a)+1/(4*b+a),condition_inf=cond)
        if k:
            row["metric"]=metric(k)
            r=Q(5,3)**(k-1)
            witness=-(575*r*r-660*r-216)/(225*r*r*(10*r+3)**2)
            check(row["metric"]["hub_three_dots"]==witness and row["metric"]["negative"]==(0 if k==1 else 4),"tripod")
            check(row["metric"]["corners"][0]==row["unit_adj_R"] and row["metric"]["corners"][1]==1/row["unit_diag"],"metric")
        for mode in ["I","G"]:
            f=inv_extra(k,mode)
            g=two*(one+f[0])+two.sqrt()+two*f[1]
            row["inverse_"+mode]=[g.show(),(g/two).show()]
        rows.append(row)
    return rows
out["electrical"]=electrical()

def stiffness(V,faces):
    L=s.zeros(len(V))
    for f in faces:
        for i,(j,k) in enumerate(pairs):
            u,v,w=(f[l] for l in [i,j,k])
            A,B=V[v]-V[u],V[w]-V[u]
            c=s.cancel(A.dot(B)/(2*abs(s.det(s.Matrix.hstack(A,B)))))
            L[v,v]+=c
            L[w,w]+=c
            L[v,w]-=c
            L[w,v]-=c
    return L
M=stiffness([O,B,C],[(0,1,2)])
for Y in [J,(O+B+C)/3,s.Matrix([Q(7,9),Q(1,9)])]:
    K=stiffness([O,B,C,Y],[(3,j,l) for j,l in pairs])
    check(all(s.simplify(z)==0 for z in K[:3,:3]-K[:3,3:]*K[3:,:3]/K[3,3]-M),"FEM")
out["cot_seed"]=M.tolist()
def benchmark():
    # Timing excluded from replayable JSON. Compare assembly-free
    # costs on the same grounded system, including factorization and one RHS.
    for k in range(1,6):
        N,E,F=graph(k)
        L=np.zeros((N,N))
        for i,j in E:
            L[i,i]+=1
            L[j,j]+=1
            L[i,j]=L[j,i]=-1
        A=L[4:,4:].copy()
        rhs=np.ones(N-4)
        def dense():
            return cho_solve(cho_factor(A,check_finite=False),rhs,check_finite=False)
        def sparse():
            c=dict.fromkeys(E,1.)
            b=[1.]*N
            fs=[]
            for u,f in reversed(F.items()):
                v=[c.pop((i,u)) for i in f]
                p=sum(v)
                w=[z/p for z in v]
                fs.append((u,f,p,w))
                for i,z in zip(f,w):
                    b[i]+=b[u]*z
                for i,j in pairs:
                    c[tuple(sorted((f[i],f[j])))]+=v[i]*w[j]
            y=[0.]*N
            y[4]=b[4]/sum(c[i,4] for i in range(4))
            for u,f,p,w in reversed(fs):
                y[u]=b[u]/p+sum(y[i]*z for i,z in zip(f,w))
            return y[4:]
        check(np.allclose(dense(),sparse(),atol=1e-11,rtol=0),"benchmark")
        def micros(fun):
            dt=[]
            for _ in range(31):
                start=time.perf_counter_ns()
                fun()
                dt.append(time.perf_counter_ns()-start)
            return sorted(dt)[15]/1000
        d,m=micros(dense),micros(sparse)
        print(k,d,m,d/m)
if "--bench" in sys.argv:
    benchmark()

# Normals are outward. Child i keeps facet i. Others have normals n_j-n_i.
def replace(G,i):
    m=G.rows
    B=s.eye(m)
    for j in range(m):
        if j!=i:
            B[j,i]=-1
    H=B*G*B.T
    a=[s.sqrt(H[j,j]) for j in range(m)]
    return s.Matrix(m,m,lambda u,v: H[u,v]/(a[u]*a[v]))
def lift(d,cox):
    # Kuhn [0,1]^d or signed chamber in [-1,1]^d
    side=1 if cox else 2
    normals=[s.eye(d).col(0)]+[(s.eye(d).col(i)-s.eye(d).col(i-1))/q for i in range(1,d)]+[-s.eye(d).col(d-1)]
    W=[1]+[q]*(d-1)+[1]
    N=s.Matrix.hstack(*normals)
    G=N.T*N
    check(N*s.Matrix(W)==s.zeros(d,1),"facets")
    r=side/sum(W)
    I=s.Matrix([side-r*(1+j*q) for j in range(d)])
    offset=s.Matrix([side]+[0]*d)
    check(all(s.cancel(z-r)==0 for z in offset-N.T*I),"inradius")
    rows=[]
    for i in range(d+1):
        a=[s.sqrt(2-2*G[i,j]) for j in range(d+1)]
        # barycentric gradients: new facet 0 has area weight sum(W)
        U=[sum(W) if j==i else W[j]*a[j] for j in range(d+1)]
        r2=side/sum(U)
        # s_i(Y)=r2, s_j(Y)=(1+a_j)*r2
        slack=s.Matrix([r2*(1+z) for z in a])
        Y=s.Matrix([side-sum(W[l]*slack[l] for l in range(j+1)) for j in range(d)])
        check(all(s.expand(z)==0 for z in offset-N.T*Y-slack) or
              all(s.cancel(z)==0 for z in offset-N.T*Y-slack),"child slack")
        row=dict(i=i,p1=W[i]/sum(W),r2=r2,p2=[z/sum(U) for z in U],centre2=list(Y))
        if d==3 and cox:
            H=replace(G,i)
            row["cos1"]=[-H[u,v] for u,v in it.combinations(range(4),2)]
            row["cos2"]=[[-K[u,v] for u,v in it.combinations(range(4),2)] for K in [replace(H,j) for j in range(4)]]
            for j in range(4):
                if j!=i:
                    check(s.simplify(H[i,j]**2-(1-G[i,j])/2)==0,"half angle")
        rows.append(row)
    return dict(tiles=math.factorial(d)*(2**d if cox else 1),I=list(I),r1=r,children=rows)
def pyramid(d):
    a=s.sqrt(2+q)
    # Side facets n=(-e1 +/- ej)/sqrt(2); equal weights
    weights=[1]+[q/(2*(d-1))]*(2*d-2)
    D=sum(weights)
    check(s.simplify(D*(1-t)-1)==0,"pyramid")
    # In a side child use a positive normal balance on the adjacent facets
    # only: base plus pairs for axes other than the chosen side.
    w=q/(2*(d-1))/D
    check(s.simplify((1/D)+2*(d-1)*w-1)==0,"pyramid masses")
    base=1/(1+q*(1+a))
    side=1/(1+a+2*q)
    # d=2 opposite side adjacent, normal distance sqrt2
    if d==2:
        side=1/(1+a+(2+q)/q) # s_base + (s_i + s_opp)/sqrt2 = 1
    check(s.simplify(1-base-q*(1+a)*base)==0,"base")
    if d>2:
        check(s.simplify(1-(1+a)*side-2*q*side)==0,"side")
    B=[D]+[a*u for u in weights[1:]]
    S=[1+q,a]+[q/(2*(d-2))]*(2*d-4) if d>2 else [1+q,a,1]
    check(s.simplify(base*sum(B)-1)==0 and s.simplify(side*sum(S)-1)==0,"pyramid grandchildren")
    return dict(p_base=1/D,p_each_side=w,r1=1-t,r2_base=base,r2_side=side,
                p2_base=[z*base for z in B],p2_side=[z*side for z in S])
def dimension(d):
    a=Q(0)
    seq=[]
    for k in range(1,6):
        a=(d-1)*a+(1+d*a)/(d+1)
        B=Q(d*d+d-1,d+1)
        check(a==(B**k-1)/(d*d-2),"clique flow")
        seq.append(a)
    # Independently reduce a depth-two simplex with all original edges present.
    f=tuple(range(d+1))
    stars={d+1:f}
    for j in f:
        stars[d+2+j]=tuple(i for i in f if i!=j)+(d+1,)
    E=set(it.combinations(f,2))|{(i,u) for u,face in stars.items() for i in face}
    c=dict.fromkeys(E,Q(1))
    for u,face in reversed(stars.items()):
        v={j:c.pop((j,u)) for j in face}
        for i,j in it.combinations(face,2):
            c[i,j]+=v[i]*v[j]/sum(v.values())
    check(set(c.values())=={1+seq[1]},"independent simplex")
    return dict(pyramid=pyramid(d),coxeter=lift(d,True),kuhn=lift(d,False),
                extras=seq,elastic=Q((d-1)**2),bars_per_joint_degree=2*d-1,D_contacts=2*d*(d-1))
def torus():
    # 3 by 3 quotient avoids loops and parallel edges
    ind=lambda i,j: 3*(i%3)+j%3
    F=[]
    for i,j in it.product(range(3),repeat=2):
        f=[ind(i,j),ind(i+1,j),ind(i+1,j+1),ind(i,j+1)]
        F.extend((9+ind(i,j),u,v) for u,v in zip(f,f[1:]+f[:1]))
    for k in range(6):
        E=Counter(tuple(sorted(e)) for face in F for e in it.combinations(face,2))
        degrees=Counter(u for e in E for u in e)
        N=len(degrees)
        check(N-len(E)+len(F)==0 and set(E.values())=={2} and N==18*3**k,"torus")
        pred=Counter({8<<k:9,4<<k:9})
        for j in range(1,k+1):
            pred[3<<(k-j)]+=36*3**(j-1)
        check(Counter(degrees.values())==pred,"degree")
        F=[(i,u,v) for i,f in enumerate(F,N) for u,v in it.combinations(f,2)]
torus()
def aspect():
    rows=[]
    for k in range(9):
        n=4<<k
        v=two*sn(n//2-1,n)/sn(1,n)
        rows.append([v.show(),2*3**k])
    return rows
out["worst_aspect_I_G"]=aspect()
out["lift"]={d:dimension(d) for d in range(2,9)}
z=-2*replace(s.Matrix([[1,-1/q,0,0],[-1/q,1,-s.Rational(1,2),0],[0,-s.Rational(1,2),1,-1/q],[0,0,-1/q,1]]),0)[2,3]
check(s.minpoly(z,x)==2*x*x+4*x+1,"irrational angle")
out["nonintegral"]=s.minpoly(z,x)
check(s.Matrix([1,-1,-1]).dot(s.Matrix([-1,1,-1]))==-1,"Maraldi")
out["slots"]={d:[(d+1)**k for k in range(1,6)] for d in [*range(2,9),15,31,63]}
for d,row in out["slots"].items():
    check(all((v&(v-1)==0)==(d in (3,7,15,31,63)) for v in row),"slot")

def stats(A):
    p=A/np.linalg.norm(A,axis=1)[:,None]
    d=p.shape[1]
    eq=ConvexHull(p).equations
    check(max(eq[:,-1])<0,"sphere")
    sep=2*np.arcsin(cKDTree(p).query(p,k=2)[0][:,1].min()/2)
    err=[]
    for j in range(1,5):
        def target(a):
            if j==2:
                return float(a[0]==a[1])/d
            if j==4:
                i,b,c,e=a
                return ((i==b)*(c==e)+(i==c)*(b==e)+(i==e)*(b==c))/(d*(d+2))
            return 0
        err.append(max(abs(np.prod(p[:,a],axis=1).mean()-target(a)) for a in it.combinations_with_replacement(range(d),j)))
    return [len(A),*map(float,[sep,np.arccos(-eq[:,-1].max()),*err])]
def sphere():
    res={}
    faces=[]
    pts=list(it.product([-1,1],repeat=3))
    for i,b in it.product(range(3),[-1,1]):
        c=np.eye(3)[i]*b
        pts.append(c)
        for u,v in it.combinations(pts[:8],2):
            if u[i]==v[i]==b and sum(x!=y for x,y in zip(u,v))==1:
                faces.append([c,u,v])
    for k in range(6):
        n=len(pts)
        check(n==12*3**k+2 and len(faces)==24*3**k,"sphere counts")
        j=np.arange(n)
        h=1-(2*j+1)/n
        a=math.pi*(3-math.sqrt(5))*j
        r=np.sqrt(1-h*h)
        res[k]=[stats(np.array(pts)),stats(np.stack([r*np.cos(a),r*np.sin(a),h],1))]
        if k==5:
            break
        new=[]
        for f in faces:
            F=np.array(f)
            w=np.array([np.linalg.norm(F[u]-F[v]) for u,v in pairs])
            y=w@F/sum(w)
            pts.append(y)
            new.extend([y,F[u],F[v]] for u,v in pairs)
        faces=new
    # 600-cell on S^3, even permutations
    phi=(1+math.sqrt(5))/2
    pts=list(it.product([-1,1],repeat=4))+list(2*np.eye(4))+list(-2*np.eye(4))
    for signs in it.product([-1,1],repeat=3):
        v=[0,signs[0],phi*signs[1],signs[2]/phi]
        for p in it.permutations(range(4)):
            if sum(i>j for i,j in it.combinations(p,2))%2==0:
                pts.append([v[i] for i in p])
    res["V120"]=stats(np.array(pts))
    check(len(pts)==120 and abs(res["V120"][1]-math.pi/5)<1e-10,"V120")
    pts=[p for p in it.product([-1,0,1],repeat=4) if any(p)]
    res["S3_0"]=stats(np.array(pts))
    for i in range(4):
        for b in [-1,1]:
            for p in it.permutations(map(float,out["lift"][3]["coxeter"]["I"])):
                for signs in it.product([-1,1],repeat=3):
                    pts.append(np.insert(np.array(p)*signs,i,b))
    res["S3_1"]=stats(np.array(pts))
    # E8 roots scaled by two. Exact fourth moments and chamber cover.
    roots=set()
    for i,j in it.combinations(range(8),2):
        for u,v in it.product([-2,2],repeat=2):
            a=[0]*8
            a[i],a[j]=u,v
            roots.add(tuple(a))
    roots.update(p for p in it.product([-1,1],repeat=8) if sum(p)%4==0)
    A=np.array(sorted(roots),dtype=np.int64)
    check(len(A)==240 and max((A@A.T-8*np.eye(240,dtype=int)).flat)==4,"roots")
    check(sum(A[:,0]**4)*80==3*64*240 and sum(A[:,0]**2*A[:,1]**2)*80==64*240,"moments")
    # |x1| >= ... >= |x8|, polar of unscaled roots
    for parity in [1,-1]:
        H=s.eye(8)
        for i in range(7):
            H[i,i+1]=-1
        H=(-H).col_join(s.Matrix([[1,1]+[0]*6,[1]*7+[parity]]))
        B=s.Matrix([0]*8+[1,2])
        best=0
        for idx in it.combinations(range(10),8):
            M=H[list(idx),:]
            if M.det():
                v=M.inv()*B[list(idx),:]
                if max(H*v-B)<=0:
                    best=max(best,v.dot(v))
        check(best==1,"E8 cover")
    R2=sum((s.sqrt(i)-s.sqrt(i-1))**2 for i in range(1,9))
    m4=sum(Q(math.comb(7,i-1)*2**i,i*i) for i in range(1,9))/(3**8-1)
    check(R2<2 and m4!=Q(3,80),"S7")
    res["S7_0"]=[6560,s.acos(s.sqrt(14)/4),s.acos(1/s.sqrt(R2)),m4-Q(3,80)]
    res["E8_exact"]=["240","pi/3","pi/4","0","0","0","0"]
    return res
out["sphere"]=sphere()
# A permanent cap free of other vertices around each projected face centre.
# First midpoint factor tan(pi/8), remaining product >= 1 - pi/4.
gap=Q(2,5)*(1-Q(22,28))*Q(7,10)*Q(7,5)
check(q-1>Q(2,5) and q/2>Q(7,10) and q>Q(7,5) and gap>Q(2,25),"cap")
out["sphere"]["S2_cover_lower_bound"]="atan(2/25)/2"
# Vertex-angle formula and aspect control on rational centroid triangles.
tri=[((0,0),(1,1),(1,-1))]
for depth in range(9):
    nxt=[]
    worst=Q(0)
    for v in tri:
        (a,b),(c,d),(e,f)=v
        twice=abs((c-a)*(f-b)-(e-a)*(d-b))
        check(twice==2*3**depth,"centroid area")
        worst=max(worst,Q(max(sum((u-w)**2 for u,w in zip(v[i],v[j])) for i,j in pairs),twice))
        g=tuple(map(sum,zip(*v)))
        if depth<8:
            for i,j in pairs:
                nxt.append((g,tuple(3*z for z in v[i]),tuple(3*z for z in v[j])))
    check(worst==2*3**depth,"centroid aspect")
    tri=nxt
# Dimension-eight radial chamber contains a pair with 2cos = 2/sqrt(3).
check(s.minpoly(2/s.sqrt(3),x)==3*x**2-4,"radial")
for d in range(2,9):
    M=s.eye(d)
    M[:,0]=s.eye(d).col(0)+s.eye(d).col(1)
    for j in range(1,d):
        M[:,j]=s.eye(d).col(j-1)-s.eye(d).col(j)
    check(abs(M.det())==2 and all(sum(M[:,j])%2==0 for j in range(d)),"D span")
    check(2*d-1 < 2*d*(d-1),"contacts")
check(s.minpoly(2*s.cos(s.pi/7),x)==x**3-x**2-2*x+1,"heptagon")
Path(__file__).with_name("lpi245_results.json").write_text(json.dumps(out,default=str,indent=1,allow_nan=False)+"\n",encoding="utf-8")
print("PASS")
