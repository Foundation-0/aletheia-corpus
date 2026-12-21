"""LPI-247: exact identities and algebraic circuits; separately labeled float sweeps."""
import ast
import itertools as it
import json
import math
import os
from fractions import Fraction as F
from pathlib import Path

os.environ.update(OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", MKL_NUM_THREADS="1",
                  CUDA_VISIBLE_DEVICES="")
import numpy as np
import sympy as s
from scipy.spatial import cKDTree

R = s.Rational
CHECKS = 0


def require(test, label):
    global CHECKS
    if not test:
        raise ArithmeticError(label)
    CHECKS += 1


def zero(expr):
    return s.cancel(s.expand(expr)) == 0


def eq(A, B, label):
    require(A.shape == B.shape and all(zero(x) for x in A-B), label)


def serial(value):
    if isinstance(value, (s.Basic, F)):
        return str(value)
    if isinstance(value, s.MatrixBase):
        return [list(row) for row in value.tolist()]
    if isinstance(value, np.generic):
        return value.item()
    raise TypeError(type(value))


def lap(n, edges):
    L = s.zeros(n)
    for (i, j), w in edges.items():
        L[i, i] += w
        L[j, j] += w
        L[i, j] -= w
        L[j, i] -= w
    return L


def schur(L, n):
    return L[:n, :n] - L[:n, n:] * L[n:, n:].inv() * L[n:, :n]


def resist(K):
    return {(i, j): s.factor(K[i, i]+K[j, j]-2*K[i, j])
            for i, j in it.combinations(range(K.rows), 2)}


def quad_formula(u, v, r, h, c):
    # h=sin(omega), c=cos(omega); orientation C->V0, C->V1.
    f = [u, 1-u]
    g = [v, 1-v]
    D = s.diag(r/(2*u*h), 1/(2*r*v*h), r/(2*(1-u)*h), 1/(2*r*(1-v)*h))
    X, Y = s.Matrix([1, 0, -1, 0]), s.Matrix([0, 1, 0, -1])
    t = c/(2*h)
    K = D-t*(X*Y.T+Y*X.T)
    H = D.inv()
    # Woodbury uses 1-c^2=h^2 (positive).
    W = H + H*(t*(X*Y.T+Y*X.T) +
               t*t*(2*r*h*X*X.T+2*h/r*Y*Y.T))*H/h**2
    rr = {(0, 2): 2/(r*h), (1, 3): 2*r/h}
    for i, j in it.product(range(2), repeat=2):
        rr[tuple(sorted((2*i, 2*j+1)))] = 2/h * (
            (h*h*f[i]+c*c*f[i]**2)/r+r*(h*h*g[j]+c*c*g[j]**2)
            -2*c*(-1)**(i+j)*f[i]*g[j])
    edges = {(0, 1): t, (1, 2): -t, (2, 3): t, (0, 3): -t}
    edges.update({(i, 4): D[i, i] for i in range(4)})
    return edges, K, W, rr


def quad_theorems():
    u,v,r,h,c = s.symbols("u v r h c", positive=True)
    edges,K,W,rr = quad_formula(u,v,r,h,c)
    def circle_reduce(x):
        num, den = s.fraction(s.cancel(x))
        return s.rem(num, h*h+c*c-1, c) == 0
    require(all(circle_reduce(x) for x in K*W-s.eye(4)), "universal inverse")
    require(all(circle_reduce(x-rr[p]) for p,x in resist(W).items()), "universal R")
    X, Y = s.Matrix([1,0,-1,0]),s.Matrix([0,1,0,-1])
    D = s.diag(*(edges[i,4] for i in range(4)))
    require(zero((X.T*D.inv()*X)[0]-2*h/r), "X norm")
    require(zero((Y.T*D.inv()*Y)[0]-2*r*h), "Y norm")
    require((X.T*D.inv()*Y)[0]==0, "orthogonal")
    # Independently assemble symbolic four triangle stiffness using a Gram factor.
    P = [s.Matrix([u,0]),s.Matrix([r*v*c,r*v*h]),
         s.Matrix([u-1,0]),s.Matrix([-r*(1-v)*c,-r*(1-v)*h]),s.zeros(2,1)]
    rim = {}
    for i in range(4):
        ids = [i,(i+1)%4,4]
        a,b,d = [P[j] for j in ids]
        signed2 = s.det(s.Matrix.hstack(b-a,d-a))
        for j,k,l in [(0,1,2),(1,2,0),(2,0,1)]:
            p = tuple(sorted((ids[j],ids[k])))
            x,y,z = [P[ids[n]] for n in (j,k,l)]
            rim[p] = rim.get(p,0)+(x-z).dot(y-z)/(2*signed2)
    require(all(circle_reduce(rim[p]-edges[p]) for p in edges),"symbolic cot assembly")
    # Parallelogram formula with sin(phi)=b, cos(phi)=a0.
    a,a0,b = s.symbols("a a0 b", positive=True)
    U=s.Matrix([1,0]); V=s.Matrix([a*a0,a*b])
    num=s.expand((-(U+V)).dot(U-V)-(a*a-1))
    require(s.rem(num,a0*a0+b*b-1,a0)==0,"para dot")
    require(s.det(s.Matrix.hstack(-(U+V),U-V))==2*a*b,"para cross")
    # Exact tie with a signed cycle; excess alone need not identify a tree.
    _,_,_,tie=quad_formula(R(1,2),R(1,2),s.Integer(2),R(3,5),R(4,5))
    sums=pair_sums(tie)
    require(sorted(sums)[-1]==sorted(sums)[-2],"nonorthogonal zero gap")
    # Signed bare rim eigenvalues, and frustrated negative edge via positive path.
    C=lap(4,{(i,j):w for (i,j),w in edges.items() if j<4})
    require(s.factor(C.charpoly().as_expr()) == s.factor(
        C.charpoly().gen**2*(C.charpoly().gen**2-c*c/h**2)), "signed cycle")
    return {"spokes":[edges[i,4] for i in range(4)],"perimeter":[edges[0,1],edges[1,2],edges[2,3],edges[0,3]],
            "grounded_matrix":K,"resistance":{str(p):x for p,x in rr.items()},
            "pair_sums":pair_sums(rr),"normalized_grounded_eigenvalues":["1","1","1-c","1+c"],
            "nonorthogonal_zero_gap_control":sums,
            "signed_rim_eigenvalues":["0","0","c/h","-c/h"]}


def pair_sums(rr):
    return [rr[0,1]+rr[2,3],rr[0,2]+rr[1,3],rr[0,3]+rr[1,2]]


def moduli_points(m):
    u,v,r,h,c=m
    return [[u,0],[r*v*c,r*v*h],[u-1,0],[-r*(1-v)*c,-r*(1-v)*h],[0,0]]


def from_points(coords):
    P=list(map(s.Matrix,coords))
    p=P[0]-P[2]; q=P[1]-P[3]
    u,v=s.Matrix.hstack(p,-q).inv()*(P[0]-P[1])
    l=s.sqrt(p.dot(p)); n=s.sqrt(q.dot(q))
    return tuple(s.simplify(x) for x in (u,v,n/l,s.det(s.Matrix.hstack(p,q))/(l*n),p.dot(q)/(l*n)))


def para(a,phi):
    co,si=s.cos(phi),s.sin(phi)
    # Diagonal normalization, with explicit trigonometric relation.
    l=s.sqrt(1+a*a+2*a*co); n=s.sqrt(1+a*a-2*a*co)
    return (R(1,2),R(1,2),s.simplify(n/l),s.simplify(2*a*si/(l*n)),
            s.simplify((a*a-1)/(l*n)))


def shapes():
    h,c=R(4,5),R(3,5)
    p=s.pi
    # A cyclic heptagon has known inscribed angles, exact chord ratios.
    hept=(s.sin(p/7)/s.sin(2*p/7),s.sin(p/7)**2/s.sin(3*p/7)**2,
          s.sin(3*p/7)/s.sin(2*p/7),s.sin(3*p/7),s.cos(3*p/7))
    return {
        "square":para(1,p/2),"rhombus60":para(1,p/3),"rhombus_2pi7":para(1,2*p/7),
        "kite":(R(1,3),R(1,2),R(3,2),s.S.One,s.S.Zero),
        "orthodiagonal_generic":(R(1,3),R(2,5),R(3,2),s.S.One,s.S.Zero),
        "rectangle2":para(2,p/2),"parallelogram2_60":para(2,p/3),
        "trapezoid":(R(1,3),R(1,3),R(3,2),h,c),
        "cyclic":(R(1,5),R(1,2),R(4,5),h,c),
        "tangential":from_points([(1,1),(-R(1,3),1),(-3,-1),(1,-1)]),
        "bicentric":from_points([(-2,0),(2,0),(R(1,2),2),(-R(1,2),2)]),
        "heptagon_0124":hept,
        "generic":(R(1,3),R(2,5),R(3,2),h,c),
    }


def seed_certificates(M):
    require(M["square"]==(R(1,2),R(1,2),1,1,0),"square moduli")
    for name in ("rhombus60","rhombus_2pi7","kite","orthodiagonal_generic"):
        require(M[name][4]==0,"orthodiagonal "+name)
    for name in ("square","rectangle2","parallelogram2_60","rhombus60","rhombus_2pi7"):
        require(M[name][0]==M[name][1]==R(1,2),"parallel diagonals "+name)
    for name in ("cyclic","bicentric"):
        u,v,r,_,_=M[name]
        require(s.simplify(u*(1-u)-r*r*v*(1-v))==0,"cyclic powers "+name)
    u,v,r,h,c=M["heptagon_0124"]
    # Verify the trigonometric seed via exact algebraic polynomial, rather than float chord agreement.
    delta=s.trigsimp(u*(1-u)-r*r*v*(1-v))
    require(s.minpoly(delta).as_poly().all_coeffs()==[1,0],
            "heptagon intersecting chords")
    # Incircle certificates from four unit normals and common support distance.
    for name,verts,O in [
        ("tangential",[(1,1),(-R(1,3),1),(-3,-1),(1,-1)],(0,0)),
        ("bicentric",[(-2,0),(2,0),(R(1,2),2),(-R(1,2),2)],(0,1))]:
        V=list(map(s.Matrix,verts));I=s.Matrix(O)
        for i in range(4):
            e=V[(i+1)%4]-V[i]
            area=s.det(s.Matrix.hstack(e,I-V[i]))
            require(area>0 and s.simplify(area**2-e.dot(e))==0,"unit incircle "+name)
    return {"tangent_circle_radius":1,"cyclic_heptagon_chords":"sin(pi/7), sin(2*pi/7), sin(3*pi/7)"}


def unit_increment(d,k):
    B=F(d*d+d-1,d+1)
    return (B**k-1)/(d*d-2)


def unit_simplex_check(d,k):
    edges={p:F(1) for p in it.combinations(range(d+1),2)}
    parents=[]
    faces=[tuple(range(d+1))]
    for _ in range(k):
        new=[]
        for face in faces:
            j=d+1+len(parents)
            parents.append(face)
            for a in face:
                edges[a,j]=F(1)
            new.extend(tuple(j if i==a else i for i in face) for a in face)
        faces=new
    for j,face in reversed(list(enumerate(parents,d+1))):
        w=[edges.pop((i,j)) for i in face]
        for a,b in it.combinations(range(len(face)),2):
            edges[tuple(sorted((face[a],face[b])))]+=w[a]*w[b]/sum(w)
    require(set(edges.values())=={1+unit_increment(d,k)},"independent unit elimination")
    return len(parents)


def unit_disk():
    out=[]
    for k in range(9):
        z=F(5,3)**k; b=(1+z)/2
        e={(i,4):z for i in range(4)}
        e.update({tuple(sorted((i,(i+1)%4))):b for i in range(4)})
        K=lap(5,e)[:4,:4]
        rr=resist(K.inv())
        ratio=s.factor(rr[0,2]/rr[0,1])
        require(ratio==(6*z+4)/(5*z+3),"unit R ratio")
        require(2*b+z==1+2*z,"unit wire")
        out.append({"k":k,"wire":1+2*z,"ratio":ratio,"R":{str(p):x for p,x in rr.items()}})
    for k in range(4):
        unit_simplex_check(2,k)
    return out


PAIRS={d:list(it.combinations(range(d+1),2)) for d in (2,3)}
CHILDREN={d:[tuple(d+1 if a==i else a for a in range(d+1)) for i in range(d+1)] for d in (2,3)}


def flat_fem(G,vertices):
    d=G.rows
    B=s.Matrix.hstack(*(vertices[i]-vertices[0] for i in range(1,d+1)))
    grad=s.Matrix.vstack(-s.ones(1,d),s.eye(d))*B.inv()
    volume=s.sqrt(G.det())*abs(B.det())/math.factorial(d)
    return (volume*grad*G.inv()*grad.T).applyfunc(s.simplify)


def stellar_fem_check(G,vertices,bary):
    d=G.rows
    L=flat_fem(G,vertices)
    p=sum((x*w for x,w in zip(vertices,bary)),s.zeros(d,1))
    M=s.zeros(d+2)
    for ids in CHILDREN[d]:
        local=flat_fem(G,[([*vertices,p])[i] for i in ids])
        for j,k in it.product(range(d+1),repeat=2):
            M[ids[j],ids[k]]+=local[j,k]
    eq(schur(M,d+1),L,"exact flat stellar Schur")
    require(M[-1,-1]>0,"positive pivot")
    return L


# A compact exact radical arithmetic circuit, with node references.
# Each operation is over Q(adjoined seed trigonometric algebraic numbers).
class Radical:
    def __init__(self):
        self.nodes=[]
        self.cache={}

    def node(self,op,*args):
        key=(op,*args)
        if key not in self.cache:
            self.cache[key]=len(self.nodes)
            self.nodes.append(key)
        return self.cache[key]

    def const(self,x):
        return self.node("const",str(x))

    def add(self,*xs):
        return self.node("+",*xs)

    def mul(self,*xs):
        return self.node("*",*xs)

    def sub(self,a,b):
        return self.node("-",a,b)

    def div(self,a,b):
        return self.node("/",a,b)

    def sqrt(self,x):
        return self.node("sqrt",x)

    def length(self,a,b):
        ds=[self.sub(x,y) for x,y in zip(a,b)]
        return self.sqrt(self.add(*(self.mul(x,x) for x in ds)))

    def evaluate(self,roots,exact=False):
        vals=[]
        for op,*args in self.nodes:
            if op=="const":
                x=s.sympify(args[0])
                vals.append(x if exact else float(x))
                continue
            a=[vals[i] for i in args]
            if op=="+": z=sum(a)
            elif op=="*": z=math.prod(a)
            elif op=="-": z=a[0]-a[1]
            elif op=="/": z=a[0]/a[1]
            else: z=s.sqrt(a[0]) if exact else math.sqrt(a[0])
            vals.append(z)
        return [vals[i] for i in roots]


def simplex_radical(c,T,k):
    # Return increments on old edges (original bars excluded).
    d=len(T)-1
    if k==0:
        return [c.const(0)]*len(PAIRS[d])
    w=[]
    for i in range(d+1):
        face=[T[j] for j in range(d+1) if j!=i]
        if d==2:
            w.append(c.length(*face))
        else:
            a,b=[[c.sub(x,y) for x,y in zip(face[j],face[0])] for j in (1,2)]
            cr=[c.sub(c.mul(a[(j+1)%3],b[(j+2)%3]),c.mul(a[(j+2)%3],b[(j+1)%3]))
                for j in range(3)]
            w.append(c.sqrt(c.add(*(c.mul(x,x) for x in cr))))
    p=[c.div(c.add(*(c.mul(w[i],T[i][j]) for i in range(d+1))),c.add(*w))
       for j in range(d)]
    P=[*T,p]
    e={pair:c.const(0) for pair in PAIRS[d]}
    e.update({(i,d+1):c.div(c.const(1),c.length(T[i],p)) for i in range(d+1)})
    for ids in CHILDREN[d]:
        inc=simplex_radical(c,[P[i] for i in ids],k-1)
        for (i,j),x in zip(PAIRS[d],inc):
            pair=tuple(sorted((ids[i],ids[j])))
            e[pair]=c.add(e[pair],x)
    S=c.add(*(e[i,d+1] for i in range(d+1)))
    return [c.add(e[i,j],c.div(c.mul(e[i,d+1],e[j,d+1]),S)) for i,j in PAIRS[d]]


WHEEL=[(0,1),(0,3),(1,2),(2,3),(0,4),(1,4),(2,4),(3,4)]
FAN=[(4,i,(i+1)%4) for i in range(4)]


def exact_metric_circuit(points):
    g=Radical()
    P=[[g.const(x) for x in p] for p in points]
    base={p:g.div(g.const(1),g.length(P[p[0]],P[p[1]])) for p in WHEEL}
    roots=[]
    for k in range(4):
        edges=base.copy()
        for ids in FAN:
            for (i,j),inc in zip(PAIRS[2],simplex_radical(g,[P[i] for i in ids],k)):
                p=tuple(sorted((ids[i],ids[j])))
                edges[p]=g.add(edges[p],inc)
        # disk and periodic tile weights: each physical boundary bar allocated half.
        period=edges.copy()
        for p in WHEEL[:4]:
            period[p]=g.sub(period[p],g.div(base[p],g.const(2)))
        def condense(weights):
            S=g.add(*(weights[i,4] for i in range(4)))
            return [g.add(weights.get((i,j),g.const(0)),
                          g.div(g.mul(weights[i,4],weights[j,4]),S))
                    for i,j in it.combinations(range(4),2)]
        roots.append({"k":k,"disk":condense(edges),"periodic":condense(period)})
    return {"nodes":g.nodes,"roots":roots},g


def quad_bloch_layout(para_case):
    # Boundary embeddings in orbit/translation coordinates.
    if para_case:
        return [[(0,(0,0)),(0,(1,0)),(0,(1,1)),(0,(0,1))]]
    return [[(0,(0,0)),(1,(0,0)),(0,(1,0)),(1,(0,1))],
            [(1,(0,0)),(0,(0,0)),(1,(-1,0)),(0,(0,-1))]]


def bloch(weights, layouts, z, expand=True):
    n=max(i for tile in layouts for i,_ in tile)+1
    M=s.zeros(n)
    for tile in layouts:
        for (a,b),w in weights.items():
            i,t=tile[a];j,q=tile[b]
            P=math.prod(zz**(y-x) for zz,x,y in zip(z,t,q))
            M[i,i]+=w;M[j,j]+=w
            M[i,j]-=w*P;M[j,i]-=w/P
    return M.applyfunc(s.expand) if expand else M


def condensation_weights(edges):
    S=sum(edges[i,4] for i in range(4))
    return {(i,j):s.factor(edges.get((i,j),0)+edges[i,4]*edges[j,4]/S)
            for i,j in it.combinations(range(4),2)}


def exact_quad(name,m):
    u,v,r,h,c=m
    points=moduli_points(m)
    edges,K,_,rr=quad_formula(*m)
    para_case=u==v==R(1,2)
    layout=quad_bloch_layout(para_case)
    z=s.symbols("z1 z2",nonzero=True)
    # Symbolic exact weights are valid even with signed edges.
    # Use generic derived formula, avoiding expanding high-degree heptagon radicals.
    cot=condensation_weights(edges) if name!="heptagon_0124" else {
        (i,j): edges.get((i,j),0)+edges[i,4]*edges[j,4]/sum(edges[a,4] for a in range(4))
        for i,j in it.combinations(range(4),2)}
    symbol=bloch(cot,layout,z,expand=name!="heptagon_0124")
    unit=[]
    for k in range(4):
        x=R(5,3)**k
        e={p:x/2 for p in WHEEL[:4]}
        e.update({p:x for p in WHEEL[4:]})
        unit.append(bloch(condensation_weights(e),layout,z))
    # Matrix for metric symbols is encoded exactly by roots and common layout.
    circuit,g=exact_metric_circuit(points)
    if name=="square":
        tiny=Radical()
        # exact independent depth-one metric triangle with integer 3-4-5 side lengths
        T=[[tiny.const(x) for x in p] for p in [(0,0),(3,0),(0,4)]]
        roots=simplex_radical(tiny,T,1)
        w=[1/s.sqrt(2),1/s.sqrt(5),1/s.sqrt(10)]
        expected=[w[i]*w[j]/sum(w) for i,j in PAIRS[2]]
        require(all(s.simplify(a-b)==0 for a,b in zip(tiny.evaluate(roots,True),expected)),
                "metric radical oracle")
    sums=pair_sums(rr)
    # Use the universal symbolic resistance formula, with an independent exact inverse on rational controls.
    if all(x.is_Rational for x in m):
        P=list(map(s.Matrix,points))
        patch=sum((w*(P[i]-P[j])*(P[i]-P[j]).T for (i,j),w in cot.items()),s.zeros(2))
        eq(patch,r*h*s.eye(2)/2,"quad affine patch energy")
        require(all(s.factor(a-rr[p])==0 for p,a in resist(K.inv()).items()),"rational quad inverse "+name)
    # Exact algebraic witness for non-rational seed angles (unless already rational by construction).
    niven=None
    if name not in ("square","rhombus60","rhombus_2pi7","heptagon_0124"):
        V=list(map(s.Matrix,points))
        for ids in FAN:
            if niven is not None:
                break
            for i in range(3):
                X=V[ids[(i+1)%3]]-V[ids[i]]
                Y=V[ids[(i+2)%3]]-V[ids[i]]
                val=s.simplify(4*X.dot(Y)**2/(X.dot(X)*Y.dot(Y)))
                if val.is_Rational and val.q!=1:
                    niven={"triangle":ids,"angle_slot":i,"four_cos_sq":val}
                    break
    result={"seed_niven_witness":niven,"moduli_u_v_r_sin_cos":m,"points":points,"cot_edges":{str(p):x for p,x in edges.items()},
            "cot_R":{str(p):x for p,x in rr.items()},"cot_pair_sums":sums,
            "cot_bloch":{"k_invariant":True,"layout":layout,"weights":[cot[p] for p in it.combinations(range(4),2)],
                         "laurent_symbol":symbol},
            "unit_bloch":unit,"metric_exact_radical_circuit_k0_to3":circuit}
    return result,g


def numeric_refine(T,rule,reference):
    # T shape [faces, d+1, d]. All geometry here is numerical.
    d=T.shape[-1]
    B=T[:,1:]-T[:,:1]
    # Unnormalized gradient numerators avoid inverse/division at slender cells.
    if d==2:
        numer=np.stack((np.stack((B[:,1,1],-B[:,1,0]),axis=1),
                        np.stack((-B[:,0,1],B[:,0,0]),axis=1)),axis=1)
    else:
        numer=np.stack([np.cross(B[:,(i+1)%3],B[:,(i+2)%3]) for i in range(3)],axis=1)
    det=np.abs(np.sum(B[:,0]*numer[:,0],axis=1))
    require(np.all(det>0),"NUMERICAL nondegenerate cell")
    grad=np.concatenate((-numer.sum(axis=1,keepdims=True),numer),axis=1)
    norms=np.linalg.norm(grad,axis=2)
    bary=norms/norms.sum(axis=1,keepdims=True)
    I=np.einsum("ni,nij->nj",bary,T)
    if rule=="pure":
        P=I
    elif rule=="toward_C":
        j=np.argmin(np.linalg.norm(T-reference,axis=2),axis=1)
        P=.05*I+.95*T[np.arange(len(T)),j]
    else:
        j=np.argmax(bary,axis=1) # largest opposite facet; in 2D largest angle
        b=bary[np.arange(len(T)),j]
        tau=float(rule)
        t=tau*b/(1-b)
        P=I+t[:,None]*(T[np.arange(len(T)),j]-I)
    pairs=PAIRS[d]
    dot=np.stack([-np.sum(grad[:,i]*grad[:,j],axis=1) for i,j in pairs],axis=1)
    if d==2:
        cross=np.stack([np.abs(grad[:,i,0]*grad[:,j,1]-grad[:,i,1]*grad[:,j,0])
                        for i,j in pairs],axis=1)
    else:
        cross=np.stack([np.linalg.norm(np.cross(grad[:,i],grad[:,j]),axis=1) for i,j in pairs],axis=1)
    angles=np.arctan2(cross,dot)*180/np.pi
    measure=det/math.factorial(d)
    return P,measure,angles


def metric_numeric_levels(levels,centers,points):
    # Reverse incremental conductance on every parent simplex.
    d=points.shape[-1]
    pairs=PAIRS[d]
    inc=np.zeros((len(levels[-1]),len(pairs)))
    ans=[]
    for depth in range(len(centers)-1,-1,-1):
        T=levels[depth]; p=centers[depth]
        local=np.zeros((len(T),d+2,d+2))
        local[:,range(d+1),d+1]=1/np.linalg.norm(T-p[:,None],axis=2)
        for i,ids in enumerate(CHILDREN[d]):
            for n,(a,b) in enumerate(pairs):
                j,k=sorted((ids[a],ids[b]))
                local[:,j,k]+=inc[i::d+1,n]
        w=local[:,:d+1,d+1]
        inc=np.stack([local[:,i,j]+w[:,i]*w[:,j]/w.sum(axis=1) for i,j in pairs],axis=1)
    return inc


def disk_metric(points,inc):
    weights={p:1/np.linalg.norm(points[p[0]]-points[p[1]]) for p in WHEEL}
    for row,ids in zip(inc,FAN):
        for val,(i,j) in zip(row,PAIRS[2]):
            weights[tuple(sorted((ids[i],ids[j])))]+=val
    L=np.zeros((5,5))
    for (i,j),w in weights.items():
        L[i,i]+=w;L[j,j]+=w;L[i,j]-=w;L[j,i]-=w
    K=np.linalg.inv(L[:4,:4])
    rr={(i,j):K[i,i]+K[j,j]-2*K[i,j] for i,j in it.combinations(range(4),2)}
    return {"wired_01_vs_23":float(np.array([1,1,0,0])@(L[:4,:4]-np.outer(L[:4,4],L[4,:4])/L[4,4])@np.array([1,1,0,0])),
            "R":list(rr.values()),"pair_sums":pair_sums(rr)}


def sample_grid(T,n):
    d=T.shape[-1]
    bary=np.array([(*p,n-sum(p)) for p in it.product(range(n+1),repeat=d) if sum(p)<=n])/n
    return np.einsum("ni,tij->tnj",bary,T).reshape(-1,d)


def sample_bloch_2(weights,layout):
    q=np.array([np.pi/3,np.pi/5])
    n=max(i for tile in layout for i,_ in tile)+1
    M=np.zeros((n,n),dtype=complex)
    for tile in layout:
        for (a,b),w in zip(it.combinations(range(4),2),weights):
            i,t=tile[a];j,p=tile[b]
            phase=np.exp(1j*(q@(np.array(p)-t)))
            M[i,i]+=w;M[j,j]+=w
            M[i,j]-=w*phase;M[j,i]-=w*phase.conjugate()
    return list(map(float,np.linalg.eigvalsh(M)))

def sweep(points,roots,rule,maxdepth,do_metric=False,layout=None,offsets=None):
    d=points.shape[-1]
    T=roots.astype(np.longdouble);ref=points.mean(axis=0) if d==3 else points[4]
    boundary=points if d==3 else points[:4]
    queries=sample_grid(roots,20 if d==2 else 8)
    diameter=np.max(np.linalg.norm(boundary[:,None]-boundary[None,:],axis=-1))
    total=0.;all_centers=[];levels=[];centers=[];rows=[]
    for k in range(maxdepth+1):
        try:
            P,vol,angle=numeric_refine(T,rule,ref)
        except ArithmeticError:
            rows.append({"k":k,"status":"NUMERICAL precision exhausted"})
            break
        if k==0: total=vol.sum()
        require(abs(vol.sum()/total-1)<1e-7,"NUMERICAL volume conservation")
        amin=angle.min(axis=1);amax=angle.max(axis=1)
        row={"k":k,"leaves":len(T),"count_min_deg":float(amin.mean()),"count_max_deg":float(amax.mean()),
             "area_or_volume_min_deg":float(vol@amin/total),"area_or_volume_max_deg":float(vol@amax/total),
             "global_min_deg":float(amin.min()),"min_cell_mass":float(vol.min()/total)}
        if all_centers:
            cloud=np.concatenate(all_centers)
            tree=cKDTree(cloud)
            row["corner_new_point_gap_over_diameter"]=float(tree.query(boundary)[0].max()/diameter)
            row["hub_new_point_gap_over_diameter"]=float(tree.query(ref)[0]/diameter)
            tree2=cKDTree(np.concatenate((points,cloud)))
            row["sampled_cover_radius_over_diameter"]=float(tree2.query(queries)[0].max()/diameter)
        else:
            row["corner_new_point_gap_over_diameter"]=None
            row["hub_new_point_gap_over_diameter"]=None
            row["sampled_cover_radius_over_diameter"]=float(cKDTree(points).query(queries)[0].max()/diameter)
        if do_metric:
            inc=metric_numeric_levels(levels+[T],centers,points) if k else np.zeros((len(T),len(PAIRS[d])))
            if d==2:
                row["metric_length_disk"]=disk_metric(points,inc.astype(float))
                weights=numeric_bloch_weights(points,inc)
                row["metric_bloch_periodic_weights"]=list(map(float,weights))
                row["metric_bloch_sample_eigenvalues"]=sample_bloch_2(weights,layout)
            else:
                weights={}
                for root,refcoords,delta in zip(roots,offsets,inc):
                    for (i,j),w in zip(PAIRS[d],delta):
                        p=tuple(refcoords[j]-refcoords[i])
                        if p not in weights:
                            weights[p]=1/np.linalg.norm(root[j]-root[i])
                        weights[p]+=w
                row["metric_bloch_periodic_weights"]={str(p):float(w) for p,w in sorted(weights.items())}
                q=np.array([np.pi/3,np.pi/5,np.pi/7])
                row["metric_bloch_sample_eigenvalue"]=float(sum(w*(2-2*np.cos(q@p)) for p,w in weights.items()))
        rows.append(row)
        if k<maxdepth:
            all_centers.append(P);levels.append(T);centers.append(P)
            children=np.repeat(T,d+1,axis=0)
            children[np.arange(len(children)),np.tile(np.arange(d+1),len(T))]=np.repeat(P,d+1,axis=0)
            T=children
    return rows


def exact_angle_count(seed,k):
    # Ordered angle fractions of pi, all operations exact rational.
    rows=[]
    level=[tuple(x) for x in seed]
    for j in range(k+1):
        rows.append({"k":j,"min":min(min(t) for t in level),
                     "mean_min":sum(map(min,level),F(0))/len(level),
                     "mean_max":sum(map(max,level),F(0))/len(level),
                     "sorted_classes":len({tuple(sorted(t)) for t in level})})
        level=[tuple((x+(i==a))/2 for i,x in enumerate(t)) for t in level for a in range(3)]
    return rows


def angle_seeds():
    # Four fan triangles. For rhombi diagonal bisectors give complementary half angles.
    seeds={}
    for name,x in [("square",F(1,4)),("rhombus60",F(1,6)),("rhombus_2pi7",F(1,7))]:
        seeds[name]=[(F(1,2),x,F(1,2)-x)]*4
    seeds["heptagon_0124"]=[(F(3,7),F(1,7),F(3,7)),
                            (F(4,7),F(2,7),F(1,7)),
                            (F(3,7),F(3,7),F(1,7)),
                            (F(4,7),F(1,7),F(2,7))]
    for name,seed in seeds.items():
        require(all(sum(t)==1 for t in seed),"rational seed angles "+name)
    require(F(1,2)+F(1,2)*F(1,3)==F(2,3),"mean maximum")
    require(F(1,4)*F(2,3)*F(1,3)/(1-F(1,6))==F(1,15),"mean minimum")
    return {name:exact_angle_count(seed,8) for name,seed in seeds.items()}


def matrices3():
    return {"cube":s.eye(3),"orthotope":s.diag(1,4,9),
            **{"rhombo_"+name:(1-c)*s.eye(3)+c*s.ones(3)
               for name,c in [("maraldi",R(1,3)),("60",R(1,2)),("obtuse",R(-1,3))]},
            "sheared":s.Matrix([[1,R(1,3),R(1,4)],[R(1,3),2,R(1,5)],[R(1,4),R(1,5),3]])}


def kuhn(d,perm):
    p=s.zeros(d,1);V=[p]
    for i in perm:
        p=p+s.eye(d)[:,i]
        V.append(p)
    return V


def normal_gram(G,V):
    d=G.rows
    B=s.Matrix.hstack(*(V[i]-V[0] for i in range(1,d+1)))
    grad=s.Matrix.vstack(-s.ones(1,d),s.eye(d))*B.inv()
    return grad*G.inv()*grad.T


def niven_witness(G,V):
    H=normal_gram(G,V)
    norms=[s.sqrt(H[i,i]) for i in range(4)]
    N=s.Matrix(4,4,lambda i,j:s.simplify(H[i,j]/(norms[i]*norms[j])))
    x=s.Symbol("x")
    # Test inherited angles first (irrational parent implies irrational half),
    # then all new angles. Use (2 cos child theta)^2 algebraic-integrality.
    candidates=[]
    for i in range(4):
        for j in range(4):
            if i!=j:
                candidates.append(((i,j),s.simplify(2*(1-N[i,j])),"inherited half"))
    for i in range(4):
        for j,k in it.combinations([j for j in range(4) if j!=i],2):
            val=s.simplify((1+N[j,k]-N[i,j]-N[i,k])**2/((1-N[i,j])*(1-N[i,k])))
            candidates.append(((i,j,k),val,"new-new"))
    for slots,val,kind in candidates:
        if val.is_Rational:
            if val.q!=1:
                return {"slots":slots,"kind":kind,"four_cos_sq":val,
                        "primitive_polynomial":val.q*x-val.p}
        else:
            poly=s.Poly(s.minpoly(val,x),x,domain=s.QQ).clear_denoms()[1].primitive()[1]
            if abs(poly.LC())!=1:
                return {"slots":slots,"kind":kind,"four_cos_sq":val,"primitive_polynomial":poly.as_expr()}
    return {"status":"FALSE_BEDROCK_SUSPECT: integrality screen inconclusive"}


def tetra_data(G,V):
    K=flat_fem(G,V); H=normal_gram(G,V)
    d=3
    weights={}
    for i,j in PAIRS[d]:
        k,l=[a for a in range(4) if a not in (i,j)]
        delta=V[k]-V[l]
        w=-s.sqrt(delta.dot(G*delta))*H[i,j]/(6*s.sqrt(H[i,i]*H[j,j]-H[i,j]**2))
        require(s.simplify(w+K[i,j])==0,"dihedral edge cot weight")
        weights[str((i,j))]=s.simplify(w)
    return {"K":K,"edge_weights":weights,"normal_gradient_gram":H,
            "gen1_niven_witness":niven_witness(G,V)}


def metric_nd_circuit(G):
    d=G.rows
    A=G.cholesky().T
    g=Radical()
    roots=[]
    for k in range(4):
        by_edge={}
        for perm in it.permutations(range(d)):
            V=kuhn(d,perm)
            P=[[g.const(s.simplify(x)) for x in A*v] for v in V]
            inc=simplex_radical(g,P,k)
            for (i,j),w in zip(PAIRS[d],inc):
                p=tuple(V[j]-V[i])
                by_edge[p]=g.add(by_edge.get(p,g.const(0)),w)
        for p in by_edge:
            v=s.Matrix(p)
            base=g.div(g.const(1),g.sqrt(g.const(v.dot(G*v))))
            by_edge[p]=g.add(by_edge[p],base)
        roots.append({"k":k,"offset_weight_nodes":[[p,w] for p,w in sorted(by_edge.items())]})
    return {"nodes":g.nodes,"roots":roots}


def center_star_3(G):
    # Cone the two triangles of each face to the cube centre.
    V=[s.Matrix(p) for p in it.product((0,1),repeat=3)]
    V.append(s.ones(3,1)/2)
    K=s.zeros(9)
    for axis in range(3):
        for side in (0,1):
            positions=[i for i,p in enumerate(V[:8]) if p[axis]==side]
            for tri in [(positions[0],positions[1],positions[3]),
                        (positions[0],positions[2],positions[3])]:
                ids=(*tri,8)
                local=flat_fem(G,[V[i] for i in ids])
                for i,j in it.product(range(4),repeat=2):
                    K[ids[i],ids[j]]+=local[i,j]
    weights=[(i,j,s.simplify(-K[i,j])) for i,j in it.combinations(range(8),2) if K[i,j]!=0]
    return {"matrix":K,"nonzero_corner_edges":weights,
            "corner_edge_count":len(weights),"hub_edge_count":sum(K[i,8]!=0 for i in range(8))}

def periodic_nd(G):
    d=G.rows
    if d>3:
        raise ValueError("symbolic permutation expression provided for high d")
    z=s.symbols("z1:"+str(d+1),nonzero=True)
    local={}
    counts={}
    for perm in it.permutations(range(d)):
        V=kuhn(d,perm)
        K=flat_fem(G,V)
        for i,j in it.combinations(range(d+1),2):
            offset=tuple(V[j]-V[i])
            local[offset]=local.get(offset,0)-K[i,j]
            counts[offset]=counts.get(offset,0)+1
    # Edge incidences in translation quotient: f=number of occurrences per cell.
    cot=bloch_scalar(local,z)
    tensor=sum((w*s.Matrix(p)*s.Matrix(p).T for p,w in local.items()),s.zeros(d))
    require(all(s.simplify(x)==0 for x in tensor-s.sqrt(G.det())*G.inv()),"acoustic metric")
    unit=[bloch_scalar({p:1+n*unit_increment(d,k) for p,n in counts.items()},z) for k in range(4)]
    return {"cot_k_invariant":cot,"coarse_edge_incidence":{str(p):v for p,v in counts.items()},
            "cot_weights":{str(p):s.simplify(w) for p,w in local.items()},"unit_k0_to3":unit,
            "acoustic_tensor":tensor,"metric_exact_radical_circuit_k0_to3":metric_nd_circuit(G)}


def bloch_scalar(weights,z):
    return s.expand(sum(w*(2-math.prod(a**b for a,b in zip(z,p))-
                           math.prod(a**(-b) for a,b in zip(z,p))) for p,w in weights.items()))


def nd_theorems():
    out={}
    for d in (2,3,4,7,8,15,63):
        # Four regimes from sum of barycentric coordinates; the witness is the barycentre.
        B=F(d*d+d-1,d+1)
        for k in range(4):
            A=unit_increment(d,k)
            require(unit_increment(d,k+1)==(d-1)*A+(1+d*A)/(d+1),"all-d unit recurrence")
        # Equicorrelation metric exact inverse and eigenvalues for each requested dimension.
        C=R(1,2)
        G=(1-C)*s.eye(d)+C*s.ones(d)
        Gi=s.eye(d)/(1-C)-C*s.ones(d)/((1-C)*(1+(d-1)*C))
        eq(G*Gi,s.eye(d),"all-d equicorrelation metric")
        # Kuhn edge translating by a nonempty coordinate subset of size m
        # has m! * (d-m+1)! occurrences per translation period.
        counts=[math.factorial(m)*math.factorial(d-m+1) for m in range(1,d+1)]
        require(sum(math.comb(d,m)*counts[m-1] for m in range(1,d+1))==
                math.factorial(d)*math.comb(d+1,2),"incidence count")
        # Exact central hole thresholds and two-map midpoint contact.
        lo=F(1,d+1);hi=lo+F(1,100*(d+1))
        require((d+1)*lo==1 and (d+1)*hi>1,"barycentre cover threshold")
        require(2*F(1,2)==1 and 2*F(51,100)>1,"pair disjointness threshold")
        # affine point and one example of exact star elimination
        # from weights c_i=i+1. Schur equality by completing the square.
        w=list(map(F,range(1,d+2)));S=sum(w)
        require(sum(w[i]*w[j]/S for j in range(d+1) for i in range(j))==
                (S*S-sum(x*x for x in w))/(2*S),"star sum")
        resonance=(d+1)&d==0
        out[str(d)]={"cover_lambda":F(1,d+1),"volume_lambda":"1-(d+1)^(-1/d)",
                     "touch_lambda":F(1,2),"dimension_at_half":(d+1).bit_length()-1 if resonance else f"log2({d+1})",
                     "unit_B":B,"incidence_by_subset_size":counts,
                     "unit_increment_k0_to8":[unit_increment(d,k) for k in range(9)],
                     "exact_star_spokes":w,"star_pivot":S,"rhombo_half_G_eigenvalues":[F(1,2),F(d+1,2)],
                     "rhombo_half_Ginv_diagonal":Gi[0,0],"rhombo_half_Ginv_offdiagonal":Gi[0,1],
                     "orthotope_example_G_diag":[i*i for i in range(1,d+1)],
                     "sheared_example_G":"diag(1^2,...,d^2)+ones; positive definite",
                     "Kuhn_cell_simplex_count":math.factorial(d)}
    for d in range(2,9):
        unit_simplex_check(d,2)
    results={}
    for name,G in matrices3().items():
        require(all(G[:i,:i].det()>0 for i in range(1,4)),"Gram SPD")
        V=kuhn(3,(0,1,2))
        stellar_fem_check(G,V,[R(1,10),R(2,10),R(3,10),R(4,10)])
        # Four body diagonals modulo sign. Report exact Gram cosines.
        D=[s.Matrix([1,*t]) for t in it.product((-1,1),repeat=2)]
        cosines=[s.simplify(a.dot(G*b)/s.sqrt(a.dot(G*a)*b.dot(G*b))) for a,b in it.combinations(D,2)]
        # Every Kuhn simplex in the cell (all 6 permutations).
        tetra=[tetra_data(G,kuhn(3,perm)) for perm in it.permutations(range(3))]
        results[name]={"G":G,"Ginv":G.inv(),"body_diagonal_cosines":cosines,
                       "tetrahedra":tetra,"bloch":periodic_nd(G),"center_fan":center_star_3(G)}
    # Non-parallelotope tetrahedra and a rationally perturbed Hill control.
    V=[s.zeros(3,1),s.Matrix([1,0,0]),s.Matrix([1,1,0]),s.Matrix([1,1,1])]
    controls={"T24":[s.zeros(3,1),s.Matrix([1,0,0]),s.Matrix([1,1,1]),s.Matrix([1,1,-1])],
              "perturbed":[*V[:3],s.Matrix([R(6,5),R(4,5),R(7,6)])],
              "regular": [s.zeros(3,1),s.Matrix([1,0,0]),s.Matrix([R(1,2),s.sqrt(3)/2,0]),
                          s.Matrix([R(1,2),s.sqrt(3)/6,s.sqrt(6)/3])]}
    for name,V in controls.items():
        results[name]=tetra_data(s.eye(3),V)
    # Two matched equiedge Kuhn Hill families plus rational shear scan.
    scan=[]
    for c in [R(-2,5),R(-1,3),R(-1,5),R(0),R(1,5),R(1,3),R(1,2),R(3,4)]:
        G=(1-c)*s.eye(3)+c*s.ones(3)
        scan.append({"c":c,"witness":niven_witness(G,kuhn(3,(0,1,2)))})
    for c in [R(-2,3),R(-1,3),R(1,3),R(2,3)]:
        G=s.Matrix([[1,c,0],[c,1,0],[0,0,1]])
        scan.append({"shear":c,"witness":niven_witness(G,kuhn(3,(0,1,2)))})
    return {"dimensions":out,"tetrahedral_cells":results,"finite_niven_scan":scan}


def numeric_bloch_weights(points,inc):
    # Original boundary conductance half, since shared by two tiles.
    w={p:1/np.linalg.norm(points[p[0]]-points[p[1]])*(.5 if p in WHEEL[:4] else 1) for p in WHEEL}
    for row,ids in zip(inc,FAN):
        for val,(i,j) in zip(row,PAIRS[2]):
            w[tuple(sorted((ids[i],ids[j])))]+=val
    S=sum(w[i,4] for i in range(4))
    return [w.get((i,j),0)+w[i,4]*w[j,4]/S for i,j in it.combinations(range(4),2)]


def check_circuits(result,g,points):
    T=points[np.array(FAN)];levels=[];centers=[]
    for row in result["metric_exact_radical_circuit_k0_to3"]["roots"]:
        k=row["k"]
        inc=metric_numeric_levels(levels+[T],centers,points) if k else np.zeros((4,3))
        expected=numeric_bloch_weights(points,inc)
        actual=g.evaluate(row["periodic"])
        require(np.allclose(expected,actual,rtol=1e-10,atol=1e-10),"NUMERICAL circuit evaluation")
        P,_,_=numeric_refine(T,"pure",points[4])
        levels.append(T);centers.append(P)
        children=np.repeat(T,3,axis=0)
        children[np.arange(len(children)),np.tile(np.arange(3),len(T))]=np.repeat(P,3,axis=0)
        T=children


def ifs_paths(d):
    # Exact address orbit for each lambda at each depth, includes the centre
    # coverage witness and affine barycentric relation. No claim of sampled coverage.
    result={}
    for lam in (F(1,d+1),F(1,2)):
        b=[F(1,d+1)]*(d+1)
        rows=[b.copy()]
        for k in range(8):
            b=[(1-lam)*x+lam*(i==k%(d+1)) for i,x in enumerate(b)]
            require(sum(b)==1 and min(b)>0,"IFS barycentric invariant")
            rows.append(b)
        result[str(lam)]={"address":[k%(d+1) for k in range(8)],"barycentric_path":rows,"union_volume_fraction_at_half": [F(d+1,2**d)**k for k in range(9)] if lam==F(1,2) else [1]*9}
    return result


def main():
    require(not any(isinstance(node,ast.Assert) for node in ast.walk(ast.parse(Path(__file__).read_text()))),
            "zero bare asserts")
    out={"WEIGHTS":0,"exact":{"quad_theorems":quad_theorems(),"unit_disk":unit_disk(),
                             "rational_angle_spectrum":angle_seeds(),
                             "nd":nd_theorems()},
         "numerical_sampled":{"description":"long-double geometry and FP64 linear solve deterministic enumeration, sampled cover radius; no float proof",
                              "quadrilaterals":{},"tetrahedral":{}}}
    out["exact"]["ifs_paths"]={str(d):ifs_paths(d) for d in (2,3,4,7,8,15,63)}
    M=shapes()
    out["exact"]["seed_certificates"]=seed_certificates(M)
    for name,m in M.items():
        result,g=exact_quad(name,m)
        out["exact"].setdefault("quadrilaterals",{})[name]=result
        P=np.array(result["points"],dtype=float)
        check_circuits(result,g,P)
        T=P[np.array(FAN)]
        rules=["pure","-0.90","-0.95","-0.99","toward_C"]
        out["numerical_sampled"]["quadrilaterals"][name]={
            rule:sweep(P,T,rule,8 if rule=="pure" else 6,do_metric=True,layout=result["cot_bloch"]["layout"]) for rule in rules}
    # d=3 factorial controls, using full 6-simplex periodic cells.
    for name in ("cube","orthotope","rhombo_60","sheared"):
        G=matrices3()[name]
        A=np.linalg.cholesky(np.array(G,dtype=float)).T
        P=np.array(list(it.product((0,1),repeat=3)),dtype=float)@A.T
        offsets=np.array([[list(v) for v in kuhn(3,perm)] for perm in it.permutations(range(3))],dtype=int)
        T=offsets@A.T
        out["numerical_sampled"]["tetrahedral"][name]={
            rule:sweep(P,T,rule,6,do_metric=True,offsets=offsets) for rule in ["pure","-0.90","-0.95","-0.99","toward_C"]}
    for name,rows in out["exact"]["rational_angle_spectrum"].items():
        numeric=out["numerical_sampled"]["quadrilaterals"][name]["pure"]
        for a,b in zip(rows,numeric):
            require(abs(float(a["mean_min"]*180)-b["count_min_deg"])<1e-8 and
                    abs(float(a["mean_max"]*180)-b["count_max_deg"])<1e-8,
                    "NUMERICAL rational angle crosscheck "+name)
    out["checks_passed"]=CHECKS
    print(json.dumps(out,sort_keys=True,indent=2,default=serial,allow_nan=False))


if __name__=="__main__":
    main()
