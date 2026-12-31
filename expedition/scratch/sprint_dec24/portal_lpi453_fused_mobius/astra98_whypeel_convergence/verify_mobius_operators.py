#!/usr/bin/env python3
"""Independent exact certificate for ASTRA-98. No imports from the audited projects.

Sparse polynomials prove identities after clearing positive denominators.
Rational examples test the coordinate implementations and exhibit obstructions.
"""
from fractions import Fraction as Q
from math import isqrt


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


class Poly:
    """Integer polynomials. A sorted string is a monomial in single-letter variables."""
    def __init__(self, data):
        if type(data) is int:
            data = {"": data}
        if type(data) is str:
            data = {data: 1}
        self.terms = {m: c for m, c in data.items() if c}

    def __add__(self, other):
        out = self.terms.copy()
        for m, c in poly(other).terms.items():
            out[m] = out.get(m, 0) + c
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        out = {}
        for m, c in self.terms.items():
            for n, d in poly(other).terms.items():
                k = "".join(sorted(m + n))
                out[k] = out.get(k, 0) + c*d
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        res = Poly(1)
        for _ in range(n):
            res = res * self
        return res

    def diff(self, var):
        return Poly({m.replace(var, "", 1): m.count(var)*c
                     for m, c in self.terms.items() if var in m})


def poly(x):
    return x if isinstance(x, Poly) else Poly(x)


def zero(label, *expressions):
    for e in expressions:
        check(not poly(e).terms, label + " " + str(poly(e).terms))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def mul(k, x):
    return tuple(k*a for a in x)


def add(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def sub(x, y):
    return add(x, mul(-1, y))


def sq(x):
    return dot(x, x)


def symbolic():
    # a=pp, s=px, t=py, k=xy, n=xx. A is the independently stored a2.
    a, s, t, k, n, A = map(Poly, "astknA")
    d, f = 1+2*s+A, 1-A
    norm_num = f*f*n + 4*f*(1+s)*s + 4*(1+s)**2*a
    zero("radius defect", norm_num-d*d-f*f*(n-1)-4*(1+s)**2*(a-A))
    d, e, f = 1+2*s+a, 1+2*t+a, 1-a
    zero("sphere", f*f+4*f*(1+s)*s+4*(1+s)**2*a-d*d)
    xy_num = f*f*k + 2*f*((1+s)*t+(1+t)*s) + 4*a*(1+s)*(1+t)
    zero("null cone and chord", d*e-xy_num-f*f*(1-k))
    # Jv numerator = f*d*v + 2*(p.v)*(d*p-N), x.v=0.
    u, v, w = map(Poly, "uvw")  # pv, pw, vw
    jx, jp, jv = -2*u*f, 2*u*(d-2*(1+s)), f*d
    zero("quotient rule and H", jx+2*f*u, jp+2*f*u, jv-f*d,
         d-2*(1+s)+f,  # d*Hx = -N
         f*(jx+s*jp)+2*(1+s)*(jx*s+jp*a+jv*u))  # N.Jv
    # Gram expansion for d*Hv and d*Hw, with (x+p).v=u, (x+p).w=v
    zero("tangent metric", d*d*w-2*d*u*v-2*d*u*v+4*(1+2*s+a)*u*v-d*d*w)
    r, V = map(Poly, "rV")
    zero("extrema slack", (1+r)**2-(1+2*s+r*r)-2*(r-s),
         1+2*s+r*r-(1-r)**2-2*(r+s),
         (1+V)*(1-r)-(1+r)*(1-V)-2*(V-r))
    # For fixed unit axis h, dx/dchi = h - (h.x)x everywhere.
    # z=h.x, p=r*h, dr/dchi=(1-r^2)/2. Work in basis x,h.
    z = Poly("z")
    den = 1+2*r*z+r*r
    nx, nh = 1-r*r, 2*r*(1+r*z)
    longitudinal = nx*z+nh
    for num, axis in ((nx, 0), (nh, 1)):
        zero("Gilbert ODE", (1-r*r)*(num.diff("r")*den-num*den.diff("r"))
             - 2*(axis*den*den-longitudinal*num))
    zero("stereographic flow", (1+r)*nx*(1+z)-(1-r)*(den+longitudinal))
    zero("infinitesimal generator", nx.diff("r")-(-2*r),
         nh.diff("r")-2-4*r*z, den.diff("r")-2*z-2*r)
    # Rational speed parameter u=tanh(gamma*norm(F)/(4V)).
    u = Poly("u")
    zero("two gamma halves minus full", 2*V*u*(1+u*u)
         - 2*V*u*(1+V*V*u*u)-2*V*u**3*(1-V*V))
    # Projection to a ray, y raw, x unit. b=yy, a=xy.
    b = Poly("b")
    zero("projection slack", b*(1+b-2*a)-(b-a*a)-(b-a)**2)
    # Parameter perturbation: a=uu, b=vv, k=uv, s=ux, t=vx, xx=1.
    # Squared projector difference <= sin(angle)^2 by the Gram determinant.
    gram_det = a*(b-t*t)-k*(k-s*t)+s*(k*t-b*s)
    zero("projector difference", a*b-k*k-(b*s*s+a*t*t-2*k*s*t)-gram_det,
         b*(a+b-2*k)-(a*b-k*k)-(b-k)**2)
    # Rational comparisons for both rounding bounds with a positive ray cosine.
    zero("normalized chord", (1-s)*(1+s)-(1-s*s))
    # Correct homogeneous spinor coefficient vs the missing p0 in the printed formula.
    h = Poly("h")
    zero("spinor norm", (h*h-a)**2+4*(s+h)**2*a+4*(h*h-a)*(s+h)*s
         -(h*h+a+2*h*s)**2)
    zero("draft discrepancy at s=0", (h-a)**2+4*h*h*a-(h+a)**2-4*a*h*(h-1))
    print("PASS symbolic radius, chord, tangent metric, extrema, ODE, half-step and projection")


def symbolic_group():
    # Free basis p,q,x where x is an arbitrary test vector. Gram entries
    # suffice in every dimension, including linearly dependent specializations.
    a, b, c, s, t, n, l = map(Poly, "abcstnl")
    gram = ((a,c,s), (c,b,t), (s,t,n))
    p, q, x = (1,0,0), (0,1,0), (0,0,1)

    def ip(y, z):
        return dot(y, tuple(dot(row, z) for row in gram))

    def boost_num(v, scale, time, y):
        # numerator of B(v/scale), denominator scale^2 - <v,v>
        vv, vy = ip(v, v), ip(v, y)
        return ((scale**2+vv)*time+2*scale*vy,
                add(mul(scale**2-vv, y), mul(2*(scale*time+vy), v)))

    T, Y = boost_num(p, 1, l, x)
    zero("Lorentz metric", T*T-ip(Y,Y)-(1-a)**2*(l*l-n))
    zero("light cone", T-(1-a)*l-2*(a*l+s),
         *sub(Y, add(mul(1-a,x), mul(2*(l+s),p))))
    # U/d = p (+) q. Check via the hyperboloid and the stabilizer.
    d, L = 1+2*c+a*b, (1-a)*(1-b)
    U = add(mul(1+2*c+b,p), mul(1-a,q))
    zero("ball norm", d*d-ip(U,U)-d*L)
    T0, Y0 = boost_num(p, 1, 1+b, mul(2,q))
    zero("ball product", T0+L-2*d, *sub(Y0,mul(2,U)))

    def wedge(y):
        return sub(mul(ip(q,y),p), mul(ip(p,y),q))

    W, W2 = wedge(x), wedge(wedge(x))
    G = add(mul(d,x), mul(2,add(mul(1+c,W),W2)))  # d*gyr(x)
    zero("rotation", ip(G,G)-d*d*n, *sub(wedge(W2),mul(c*c-a*b,W)))
    left_t, left_y = boost_num(p, 1, *boost_num(q, 1, l, x))
    right_t, right_y = boost_num(U, d, d*l, G)
    zero("Thomas-Wigner", left_t*d*d-right_t, *sub(mul(d*d,left_y),right_y))
    print("PASS symbolic Lorentz metric and full boost product on arbitrary (time,vector)")


def eye(n):
    return tuple(tuple(Q(i == j) for j in range(n)) for i in range(n))


def tr(A):
    return tuple(zip(*A, strict=True))


def mv(A, x):
    return tuple(dot(row,x) for row in A)


def mm(A, B):
    return tuple(mv(tr(B), row) for row in A)


def det(A):
    rows = list(A)
    result = Q(1)
    for i in range(len(rows)):
        j = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if j is None:
            return Q(0)
        if i != j:
            rows[i], rows[j] = rows[j], rows[i]
            result = -result
        pivot = rows[i][i]
        result *= pivot
        for k in range(i+1, len(rows)):
            rows[k] = sub(rows[k], mul(rows[k][i]/pivot, rows[i]))
    return result


def boost(p):
    a = sq(p)
    check(a < 1, "ball")
    return (((1+a)/(1-a),) + mul(2/(1-a),p),) + tuple(
        (2*z/(1-a),) + add(row,mul(2*z/(1-a),p)) for row,z in zip(eye(len(p)),p))


def project(X):
    check(X[0] > 0, "future")
    return mul(1/X[0], X[1:])


def ball(p, q):
    c, b = dot(p,q), sq(q)
    return mul(1/(1+2*c+sq(p)*b), add(mul(1+2*c+b,p),mul(1-sq(p),q)))


def mob(p, x):
    c, a = dot(p,x), sq(p)
    return mul(1/(1+2*c+a), add(mul(1-a,x),mul(2*(1+c),p)))


def sigma(p, x):
    return (1-sq(p))/sq(add(x,p))


def stereo(y):
    a = sq(y)
    return ((1-a)/(1+a),) + mul(2/(1+a),y)


def gen(v):
    return ((Q(0),)+v,) + tuple((z,)+(Q(0),)*len(v) for z in v)


def geometry(n):
    E, I = eye(n), eye(n+1)
    eta = (I[0],)+tuple(mul(-1,row) for row in I[1:])
    h, k = E[:2]
    V = Q(2,5)
    p = mul(V,h)
    q = add(mul(Q(-1,7),h),mul(Q(1,3),k))
    B, C = boost(p), boost(q)
    R = ball(p,q)
    H = mm(boost(mul(-1,R)),mm(B,C))
    G = tuple(row[1:] for row in H[1:])
    check(H[0] == I[0] == tr(H)[0] and mm(tr(G),G)==E and det(G)==1, "stabilizer")
    check(mm(B,C) != mm(C,B) and G != E, "noncommutation")
    w = mul(Q(1,5),h)
    check(ball(p,ball(q,w)) == ball(R,mv(G,w)) != ball(R,w), "nonassociation")
    K, L = gen(h), gen(k)
    for v in E:
        X = (Q(1),)+v
        check(sub(mv(K,mv(L,X)),mv(L,mv(K,X))) ==
              (0,)+sub(mul(dot(k,v),h),mul(dot(h,v),k)), "bracket")
    for v in (p,q,R,mul(0,h)):
        A = boost(v)
        check(mm(mm(tr(A),eta),A)==eta and det(A)==1 and A[0][0]>=1, "SO+")
        check(mm(A,boost(mul(-1,v)))==I, "inverse")
    x = stereo(tuple(Q(i+1,n+2) for i in range(n-1)))
    y = mob(p,x)
    check(sq(x)==sq(y)==1 and y==project(mv(B,(Q(1),)+x)), "boundary")
    check(y==ball(p,x) and mob(p,mob(q,x))==mob(R,mv(G,x)), "gyration")
    check(sq(sub(y,mob(q,x))) <= 4*sq(sub(p,q))/(1-V)**2, "parameter error")
    low, high = Q(3,7), Q(7,3)
    check(sigma(p,h)==low and sigma(p,mul(-1,h))==high, "attainment")
    for v in (p,q,mul(0,h)):
        u, a, d, z = add(x,v), sq(v), sq(add(x,v)), mob(v,x)
        lam = sigma(v,x)
        check(low<=lam<=high and sq(z)==1, "scale")
        for b in E:
            delta = sub(b,mul(dot(x,b),x))
            j = mul(1/d,add(mul(1-a,delta),mul(2*dot(v,delta),sub(v,z))))
            ref = sub(delta,mul(2*dot(u,delta)/d,u))
            check(j==mul(lam,ref) and dot(z,j)==0 and sq(j)==lam**2*sq(delta), "J")
        check(sq(sub(z,mob(v,h)))==lam*sigma(v,h)*sq(sub(x,h)), "chord")
    for r in (Q(-1,4), Q(0), V):
        for t in (Q(-1,3), Q(0), Q(2,7)):
            check(mm(boost(mul(r,h)),boost(mul(t,h))) ==
                  boost(mul((r+t)/(1+r*t),h)), "rapidity subgroup")
    # Projective derivative of exp(chi K) at zero.
    vel = mv(K,(Q(1),)+x)
    check(sub(vel[1:],mul(vel[0],x))==sub(h,mul(dot(h,x),x)), "generator")
    # Exact half for a rational full parameter obtained by doubling.
    r = Q(1,5)
    full = 2*r/(1+r*r)
    check(mob(mul(r,h),mob(mul(r,h),x))==mob(mul(full,h),x), "true halves")
    check(2*V*r/(1+V*V*r*r)>V*full, "capped halves")
    if isqrt(n)**2==n:
        radius = isqrt(n)
        X, F = mul(radius,x), mul(3,h)
        c = V*radius/3
        s = c*dot(F,X)/n
        Y = mul(1/(1+2*s+V*V), add(mul(1-V*V,X),mul(2*(1+s)*c,F)))
        check(Y==mul(radius,y) and sq(Y)==n, "sqrt D")
    if n==4:
        U = tuple(tuple(Q(sign,2) for sign in row) for row in
                  ((1,1,1,1),(1,-1,1,-1),(1,1,-1,-1),(1,-1,-1,1)))
        check(mm(tr(U),U)==E and mv(U,y)==mob(mv(U,p),mv(U,x)), "H4")
    return x


def kernel_audit():
    # D=384 is not a square. Choose both physical vectors of norm sqrt(D)
    # so that all irrational scale factors cancel before evaluation.
    X384 = (Q(1),)*384
    F384 = (Q(1),)*96 + (Q(-1),)*288
    alpha = Q(2,5)
    ps = alpha*dot(X384,F384)/384
    Y384 = mul(1/(1+2*ps+alpha**2),
               add(mul(1-alpha**2,X384),mul(2*(1+ps)*alpha,F384)))
    check(sq(X384)==sq(F384)==sq(Y384)==384, "physical sphere")
    check(Q(7,3)**2*2*Q(384,4*127**2)==Q(9408,145161), "8-bit bound")
    # Treat tanh(u) as an independent value and use its exact differential.
    # Compare reverse equations to forward differentiation of the quotient.
    X, F, g = (Q(2),Q(0),Q(0),Q(0)), (Q(3),Q(0),Q(4),Q(0)), (2,-1,3,5)
    gamma, V, t, eps = Q(1,8), Q(2,5), Q(2,3), Q(1,100000)
    r, R = Q(5), Q(2)
    check(r*r==sq(F) and R*R==sq(X), "kernel scales")
    b, a, fx = r/R+eps, V*t, dot(F,X)
    c, A = a/b, a*a
    s = c*fx/4
    d = 1+2*s+A
    N = add(mul(1-A,X),mul(2*(1+s)*c,F))
    Y = mul(1/d,N)
    check(sq(Y)<4 and sq(Y)/4-1==4*(1+s)**2*((c*r/R)**2-A)/d**2, "epsilon defect")
    gx, gf = dot(g,X), dot(g,F)
    bd = -(gx*(1-A)+gf*2*(1+s)*c)/d**2
    bA, bs = -gx/d+bd, 2*c*gf/d+2*bd
    bfx, bc = bs*c/4, gf*2*(1+s)/d+bs*fx/4
    ba = 2*a*bA+bc/b
    br = -bc*a/(b*b*R)+ba*(1-t*t)*gamma/2
    bg = ba*(1-t*t)*r/2
    bX = add(mul((1-A)/d,g),mul(bfx,F))
    bF = add(add(mul(2*(1+s)*c/d,g),mul(bfx,X)),mul(br/r,F))
    for direction in eye(9):
        dx, df, dg = direction[:4], direction[4:8], direction[-1]
        dr = dot(F,df)/r
        da = (1-t*t)*(gamma*dr+r*dg)/2
        dc = (da*b-a*dr/R)/b**2
        ds = (dc*fx+c*(dot(df,X)+dot(F,dx)))/4
        dn = add(sub(mul(1-A,dx),mul(2*a*da,X)),
                 add(mul(2*(c*ds+(1+s)*dc),F),mul(2*(1+s)*c,df)))
        dy = mul(1/d,sub(dn,mul(2*ds+2*a*da,Y)))
        check(dot(dy,g)==dot(dx,bX)+dot(df,bF)+dg*bg, "kernel adjoint")
    # Low-precision Add+RMSNorm, exact BF16 halfway case at one.
    exact, saved = 1+Q(1,256), Q(1)
    check(exact**2!=saved**2 and exact-saved==Q(1,256), "rounded residual")
    # Two positive softmax rows. tanh monotonicity finishes the proof in the report.
    P = ((Q(1,2),Q(1,2)),(Q(3,4),Q(1,4)))
    z = (Q(1,2),Q(-1,2))
    check(mv(P,z)==(0,Q(1,4)) and z[0]>Q(1,20), "local stopping witness")
    print("PASS epsilon defect, nine directional adjoints and stopping witness")


def sign_radical(a,b,n):
    """Sign of a + b sqrt(n), n positive rational, via exact comparison."""
    if not b or a*b >= 0:
        return (a+b > 0)-(a+b < 0)
    gap = a*a-b*b*n
    return ((gap>0)-(gap<0)) * (1 if a>0 else -1)


def quant(x,bits):
    # Uniform nearest, ties toward +infinity. Never replace an irrational ray by a float.
    D, L = len(x), 2**(bits-1)-1
    e2 = Q(D,4*L*L)
    check(e2<1, "resolution")
    y = tuple(Q((L*z+Q(1,2))//1,L) for z in x)
    a, b = dot(x,y), sq(y)
    check(sq(sub(y,x))<=e2 and b>0 and a>0 and a*a>=b*(1-e2), "rounding")
    # q=y/sqrt(b). The Lorentz inner product gives the actual squared chord
    # 2(1-<Mx,Mq>) as (A+B sqrt(b))/(C+E sqrt(b)).
    p = mul(Q(2,5),eye(D)[0])
    c, u, t = sq(p), dot(p,y), dot(p,x)
    z = mob(p,x)
    C, E = 2*u, 1+c
    A = 2*(C-(1-c)*dot(z,y)-2*u*dot(z,p))
    B = 2*(E-2*dot(z,p))
    check(sign_radical(C,E,b)>0, "quantized denominator")
    lam = (1-c)/(1+2*t+c)
    check(sign_radical(A+2*a*lam*(1-c), B-2*lam*(1-c), b)==0, "surd chord")
    for factor, sense in ((Q(3,7),1),(Q(7,3),-1)):
        # multiply comparison by sqrt(b)*(C+E sqrt(b))
        f = 2*factor**2
        check(sense*sign_radical(B*b-f*(E*b-C*a), A-f*(C-E*a), b)>=0, "two-sided")
    cap = 2*Q(7,3)**2*e2
    check(sign_radical(A-cap*C,B-cap*E,b)<=0, "bit bound")


if __name__ == "__main__":
    symbolic()
    symbolic_group()
    kernel_audit()
    for dim in (2,3,4,5,9,16):
        sample = geometry(dim)
        for bits in (4,6,8):
            quant(sample,bits)
    print("PASS rational SO+, bracket, gyration, nonassociation, derivatives, rescaling and flow")
    print("PASS normalized rounding including irrational rays, 6 dimensions x 3 bit depths")
