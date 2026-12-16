"""Independent rational and symbolic checks. No numerical search or imported witnesses.
The report supplies the analytic and topological arguments. Run with -I -B.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import comb
from pathlib import Path
import json
import sympy as s

def check(ok, name):
    if not ok:
        raise AssertionError(name)

def identity(expr, name):
    check(not s.sympify(expr).has(s.Float), 'inexact ' + name)
    check(s.cancel(expr) == 0, name)

def must_fail(test, name):
    try:
        test()
    except AssertionError as exc:
        check(str(exc) == name, 'wrong failure ' + name)
    else:
        raise AssertionError('negative control accepted ' + name)

def up(x):
    scale = 10**12
    return str(Q(-((-x * scale) // 1), scale))

def area(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])

def krawczyk(P, weights, alpha, center, radius, kind):
    # F = grad U / alpha, J = Hess U / alpha. |D J_ij| <= s(s+5) w/r.
    x,y=center
    check(type(alpha) is int and alpha>0 and alpha%2==0,'even exponent')
    check(len(P)==len(weights)==4 and min(weights)>0, 'positive four')
    check(all(type(v) in (Q,int) for v in (*weights,*center,radius,*sum(P,()))), 'exact data')
    check(radius>0 and kind in (1,-1), 'box specification')
    for i in range(4):
        a,b=P[i-1],P[i]
        check(area(a,b,P[(i+1)%4])>0,'strict convexity')
        margin=radius*(abs(a[0]-b[0])+abs(a[1]-b[1]))
        check(area(a,b,center)>margin,'box outside hull')
    gx=gy=A=B=C=E=Q(0)
    power=alpha+2
    for (i,j),q in zip(P,weights,strict=True):
        dx,dy=i-x,j-y
        rr=dx*dx+dy*dy
        lower=rr-2*radius*(abs(dx)+abs(dy))
        check(lower>0,'site separation')
        w=Q(q)/rr**(power//2)
        gx+=w*dx
        gy+=w*dy
        m=power*w/rr
        A+=m*dx*dx-w
        B+=m*dx*dy
        C+=m*dy*dy-w
        # All four entries of J(X)-J(c) belong to [-E,E].
        E+=2*radius*power*(power+5)*q*max(1,1/lower)/lower**(power//2)
    det=A*C-B*B
    check(det*kind>0 and A+C>0,'wrong inertia')
    norm=(max(abs(C),abs(A))+abs(B))/abs(det)
    contraction=2*E*norm
    shift=max(abs(C*gx-B*gy),abs(A*gy-B*gx))/abs(det)
    K=shift/radius+contraction
    check(K<1,'Krawczyk containment')
    check(det*kind>E*(abs(A)+abs(C)+2*abs(B))+2*E**2,'determinant interval')
    if kind==1:
        check(A>E,'leading minor')
    return dict(center=list(map(str,center)),index=kind,
                K_over_radius_upper=up(K),norm_I_minus_CJ_upper=up(contraction),
                center_shift_over_radius_upper=up(shift/radius))

def quad():
    examples=[
        (20,7,9,(1,10**14,1,10**19),[
            (0,-339229261305754,1),(174859114896447,1153675267284341,1),
            (889266408219095,-996583324142541,-1),(0,-53335361055711,-1),
            (0,1144987481581740,-1),(549367630740684,1228614854054711,-1)]),
        (30,5,5,(1,10**13,1,10**20),[
            (0,-302728287191233,1),(249543427486258,1289202005701740,1),
            (815407721871205400182135547375,-922961390489179017572186043078,-1),(0,-11560959722369,-1),
            (0,1273345856074028,-1),(560930812792735,1356744312776606,-1)]),
        (50,3,3,(10,1,10,10**23),[
            (0,-196432911623389,1),(83229269735902,1435742816969154,1),
            (729733719141475442492591836799,-810798842575573669524328996426,-1),(0,-2419481859348,-1),
            (0,1432774555531275,-1),(448123426602044,1522307722782726,-1)])]
    records=[]
    radius=Q(1,10**10)
    for a,t,b,q,rows in examples:
        P=((1,0),(0,t),(-1,0),(0,-b))
        boxes=[]
        pts=[]
        for X,Y,kind in rows:
            for sign in ((1,-1) if X else (1,)):
                scale,rad=(10**30,Q(1,10**23)) if X>10**15 else (10**15,radius)
                c=Q(sign*X,scale),Q(Y,scale)
                check(all(max(abs(u-c[0]),abs(v-c[1]))>2*radius for u,v in pts),'overlap')
                pts.append(c)
                boxes.append(dict(krawczyk(P,q,a,c,rad,kind),radius=str(rad)))
        check(len(boxes)==9 and sum(v['index'] for v in boxes)==-3,'nine roots')
        records.append(dict(alpha=a,points=P,charges=q,boxes=boxes))
        must_fail(lambda:krawczyk(P,q,a,pts[0],radius,-1),'wrong inertia')
        must_fail(lambda:krawczyk(P,q,a,(0,0),radius,-1),'Krawczyk containment')
        must_fail(lambda:krawczyk(P,q,a,P[0],radius,1),'box outside hull')
        must_fail(lambda:krawczyk(P,q[:-1],a,pts[0],radius,1),'positive four')
        must_fail(lambda:krawczyk(P,q,a,(False,0),radius,1),'exact data')
    return records

def asymptotic():
    P=((1,0),(0,Q(10,3)),(-1,0),(0,Q(-11,3)))
    scale=(1,Q(225,221),1,9)
    out=[]
    for p in [(0,Q(-5,12)),(Q(1,4),Q(19,12)),(Q(-1,4),Q(19,12))]:
        r=[(i-p[0])**2+(j-p[1])**2 for i,j in P]
        z=[Q(x)/w for x,w in zip(r,scale,strict=True)]
        active=[i for i in range(4) if z[i]==min(z)]
        check(len(active)==3,'triple tie')
        g=[((P[i][0]-p[0])/r[i],(P[i][1]-p[1])/r[i]) for i in active]
        bary=[area(g[i-2],g[i-1],(0,0))/area(*g) for i in range(3)]
        check(min(bary)>0 and sum(bary)==1,'interior of active gradient triangle')
        check(all(sum(w*e[j] for w,e in zip(bary,g,strict=True))==0 for j in (0,1)),'balance')
        out.append(dict(p=list(map(str,p)),weighted_R=list(map(str,z)),active=active,
                        gradient_barycentrics=list(map(str,bary))))
    return out

def triangle():
    # Work in Cartesian coordinates, with arbitrary displacements.
    x=s.symbols('x:3')
    y=s.symbols('y:3')
    v=list(zip(x,y,strict=True))
    R=[a*a+b*b for a,b in v]
    cross=[x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3)]
    double=area(*v)
    identity(sum(cross)-double,'subtriangle areas')
    # Each row is the homogeneous lift R_i (1, Re e_i, Im e_i).
    lift=s.Matrix([[a*a+b*b,a*a-b*b,2*a*b] for a,b in v])
    identity(lift.det()+4*s.prod(cross),'orientation reversal')
    U,V,W=s.symbols('U V W')
    S=sum((a*s.Matrix(u)*s.Matrix(u).T for a,u in zip((U,V,W),v,strict=True)),s.zeros(2))
    identity(S.det()-(V*W*cross[0]**2+W*U*cross[1]**2+U*V*cross[2]**2),'Cauchy Binet')
    a,b,c,A,B,C=s.symbols('a b c A B C')
    # Clear R1 R2 R3. These three checks use formal barycentrics and squared ranges.
    detN=b*c*(double*a)**2*A+c*a*(double*b)**2*B+a*b*(double*c)**2*C
    identity(detN-double**2*a*b*c*(a*A+b*B+c*C),'discriminant numerator')
    d,u,h=s.symbols('d u h')
    S2=s.Matrix([[1+u,h],[h,1-u]])/2
    identity((2*d*S2-s.eye(2)).det()-(d-1)**2+d*d*(u*u+h*h),'trace one')
    # Independent complex symbols and conjugates. Affine interpolation on the sites.
    z,w,Z,Y,T,L,p,q,g,k=s.symbols('z w Z Y T L p q g k')
    # p,q are the two slopes, g,k their conjugates. Y=conj Z and L=conj T.
    point=(Z+p*z+q*w)
    identity((point/z)-(Z/z+p+q*w/z),'interpolate inverse displacement')
    identity(point/w-(Z/w+p*z/w+q),'interpolate second quotient')
    X,H=s.symbols('X H')
    ratio=(z-X)/(w-H)
    identity(s.diff(ratio,X).subs({X:0,H:0})+1/w,'Wirtinger p')
    identity(s.diff(ratio,H).subs({X:0,H:0})-z/w**2,'Wirtinger pbar')
    DZ=p-T
    DconjZ=2*k+Y*(L+g)
    rhs=2*Z*k+Y*Z*g-q*Y**2
    identity((Y*DZ+Z*DconjZ-rhs).subs(T,Z*L+p+q*Y),'gradient cancellation')
    # Directional cubic after substituting charge, differentiated at fixed q.
    al,t,beta,rr=s.symbols('al t beta rr',positive=True)
    jet=(1+(-2*beta*t+t*t)/rr)**(-al/2)
    D3=s.diff(jet,t,3).subs(t,0)*rr/(al*(al+2))
    identity(D3-((al+4)*beta**3/rr**2-3*beta/rr),'null cubic')
    # Real rational cross-check of the full moving-barycentric derivative and
    # exact Krawczyk test of a non-equilateral image cusp with rational data.
    example=triangle_cusp()
    return dict(orientation_factor=-4,gradient='2 Z conj(c) + |Z|^2 conj(b) - c conj(Z)^2',
                discriminant='4 d^2 A^2 prod(mu) J - (2 d - 1) prod(R)',
                ordinary_image_example=example)

def fourth():
    r,m,V,B,C,t=s.symbols('r m V B C t')
    moments=[1,m,V+m*m,B+3*m*V+m**3,C+4*m*B+6*m*m*V+m**4]
    # Direct fourth derivative of a composite function via Faà di Bruno.
    def falling(x,n):
        return s.prod(x-j for j in range(n))
    a,b,c,d=[falling(r,i)*moments[i] for i in range(1,5)]
    raw=d/r+falling(1/r,2)*(4*a*c+3*b*b)+6*falling(1/r,3)*a*a*b+falling(1/r,4)*a**4
    slack=C-V**2-B**2/V
    sos=12*V*(m+(2-r)*B/(3*V))**2+(1+r)*(3-2*r)*V**2
    sos+=(2-r)*(3-r)*slack+(1+r)*(2-r)*B**2/(3*V)
    identity(raw-(r-1)*sos,'fourth derivative SOS')
    h,b0,c0,e0,f0=s.symbols('h b0 c0 e0 f0')
    # Tangent derivative of (K dot grad) Schur at a null tangency.
    x,y=s.symbols('x y')
    F=h*x*x/2+b0*x*y*y/2+c0*x*x*y/2+e0*y**4/24+f0*x*y**3/6
    A=s.diff(F,x,2)
    B=s.diff(F,x,y)
    C=s.diff(F,y,2)
    D=C-B**2/A
    K_D=s.diff(D,y)-B*s.diff(D,x)/A
    identity(s.diff(K_D,y).subs({x:0,y:0})-e0+3*b0**2/h,'crossing sign')
    # Along a critical graph x=x(y), gamma'=x'(1,w_x).
    u,v,w=s.symbols('u v w')
    identity(s.det(s.Matrix([[u,u*v],[t,t*v+2*u*w]]))-2*u**2*w,'cusp jet determinant')
    return dict(fourth_SOS='M4=(r-1) M0 times positive sum in report',
                kernel_crossing='F_yyyy - 3 F_xyy^2/F_xx',
                cusp_area='2 xpp^2 w_xy')

def triangle_cusp():
    # Vertices (1,0),(-1,0),(0,2). Variables are displacements from (0,1).
    x,y=s.symbols('x y')
    v=[s.Matrix([a-x,b-1-y]) for a,b in ((1,0),(-1,0),(0,2))]
    w=[(1-y+2*x)/4,(1-y-2*x)/4,(1+y)/2]
    R=[u.dot(u) for u in v]
    at={x:0,y:0}
    q=[(a*b**2).subs(at) for a,b in zip(w,R,strict=True)]
    check(q==[1,1,s.Rational(1,2)],'cusp charges')
    H=-s.eye(2)*s.prod(R)
    for i in range(3):
        H+=4*w[i]*v[i]*v[i].T*R[i-2]*R[i-1]
    H=H.applyfunc(s.expand)
    check(H.subs(at)==s.diag(0,8),'cusp kernel')
    u=s.Matrix([H[1,1],-H[0,1]])
    Z=s.Integer(0)
    # Build cubic in polynomial arithmetic with sparse coefficient dictionaries.
    def poly(f):
        return s.Poly(f,x,y,domain=s.QQ)
    for i in range(3):
        h=poly(v[i].dot(u))
        Z+=poly(w[i]*R[i-2]**2*R[i-1]**2)*(6*h**3-3*h*poly(R[i])*(poly(u[0])**2+poly(u[1])**2))
    equations=[poly(H.det()),Z]
    check(all(f.coeff_monomial(1)==0 for f in equations),'simultaneous root')
    J=s.Matrix([[f.coeff_monomial(t) for t in (x,y)] for f in equations])
    check(J.det()!=0,'cusp transversality')
    inverse=J.inv()
    rad=s.Rational(1,10**6)
    # Bound polynomial Jacobian in centered coordinates by the absolute coefficient sum.
    errors=s.Matrix(2,2,lambda i,j:sum(abs(v)*rad**sum(e) for e,v in
                     equations[i].diff((x,y)[j]).terms() if sum(e)))
    prod=inverse.applyfunc(abs)*errors
    K=max(sum(prod.row(i)) for i in (0,1))
    check(K<1 and 3*rad<1,'cusp Krawczyk')
    potential=sum(a/b for a,b in zip(q,R,strict=True))
    check([s.diff(potential,t).subs(at) for t in (x,y)]==[0,0],'fixed gradient')
    check(s.hessian(potential,(x,y)).subs(at)==s.diag(0,4),'fixed Hessian')
    identity(s.diff(potential,x,3).subs(at),'fixed cubic')
    # At this example the fixed and substituted determinant gradients need not agree.
    moving=(H.det()/s.prod(R)**2)
    check(s.diff(moving,y).subs(at)!=0,'smooth physical level')
    return dict(vertices=[[1,0],[-1,0],[0,2]],charges=list(map(str,q)),alpha=2,p=[0,1],
                det_jacobian=str(J.det()),radius=str(rad),K_over_radius_upper=up(Q(K)))
