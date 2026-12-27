#!/usr/bin/env python3
"""Independent interval verifier for the closed Grid-Cert-Q benchmark suite."""
import fractions
import hashlib
import json
import math
import sys

F = fractions.Fraction
# Bind only the problem statements. No time, trajectory or proof is hashed here.
PROBLEMS = {
    "aware":"3a9d2faa3e0841485fe58e4f94fad43bfaa1ef25a682611a5b13c2163aa1aab4",
    "droop":"8f509bf3794c579a5a62a82c6904782e2de9a02932b89e885a9a29a554d20d3b",
    "mesh4":"e674b7a386ae96fc47a654120114b5602db87ab33fc1c04ebcf06884b4071aaf",
    "mesh9":"f391c81f29d00c4ccd66ef4592fe6d3cc570d1142e78d4a64d12a11a5d49eb72"
}
SUITE = ("droop_safe","droop_unsafe","aware_safe","aware_unsafe","mesh4","mesh9")

class BadProof(Exception):
    pass

class BadData(Exception):
    pass

def require(ok, msg):
    if not ok:
        raise BadProof(msg)

def schema(ok):
    if not ok:
        raise BadData("invalid structure or token")

def keys(d, fields):
    schema(type(d) is dict and set(d)==set(fields.split()))

def array(v, n):
    schema(type(v) is list and len(v)==n)
    return v

def reject_token(v):
    raise BadData("noninteger numeric token")

def unique(items):
    d = dict(items)
    schema(len(d)==len(items))
    return d

def rational(v):
    schema(type(v) is str and 0 < len(v) <= 512 and all(c in "-0123456789/" for c in v))
    try:
        q = F(v)
    except (ValueError, ZeroDivisionError):
        raise BadData("bad rational") from None
    schema(str(q)==v)
    return q

# Directed bounds in units of 2^-108. All operations return closed intervals.
U = 2**108

class Interval:
    __slots__ = ("l","h")
    def __init__(self, l, h):
        require(l<=h,"empty interval")
        self.l,self.h = l,h

    def __add__(self,b):
        return Interval(self.l+b.l,self.h+b.h)

    def __neg__(self):
        return Interval(-self.h,-self.l)

    def __sub__(self,b):
        return Interval(self.l-b.h,self.h-b.l)

    def __mul__(self,b):
        t = (self.l*b.l,self.l*b.h,self.h*b.l,self.h*b.h)
        return Interval(min(t)//U, -(-max(t)//U))

    def times(self,a):
        p,q = a.numerator,a.denominator
        x,y = self.l*p,self.h*p
        return Interval(min(x,y)//q,-(-max(x,y)//q))

    def mag(self):
        return max(-self.l,self.h)

    def inside(self,b):
        return b.l<=self.l and self.h<=b.h

    def mid(self):
        return F(self.l+self.h,2*U)

    def bounds(self):
        return F(self.l,U),F(self.h,U)

def point(q):
    return Interval(q.numerator*U//q.denominator,-((-q.numerator*U)//q.denominator))

Z = point(0)
ONE = point(1)

def span(a,b):
    return Interval(point(a).l,point(b).h)

def box(v,n):
    out = []
    for pair in array(v,n):
        a,b = array(pair,2)
        schema(all(type(k) is int and abs(k)<=128*2**60 for k in pair))
        out.append(Interval(a<<48,b<<48))
    return out

def trig(x):
    # Taylor polynomial through degree 72. 8^73/73! < 2^-108.
    require(x.mag()<=8*U,"phase outside proof domain")
    m = (x.l+x.h)//2
    r = x.h-m
    a = Interval(m,m)
    s,c,t = Z,ONE,ONE
    for j in range(1,73):
        t = (t*a).times(F(1,j))
        if j%2:
            s = s+t if j%4==1 else s-t
        else:
            c = c+t if j%4==0 else c-t
    def widen(v,d):
        pad = 1 + ((2*(d.mag()+1)+r)*r+2*U-1)//(2*U)
        return Interval(max(-U,v.l-pad),min(U,v.h+pad))
    return widen(s,c),widen(c,s)

# Kron via a real block system. Solve simultaneously for the internal injections.
def eliminate(left,right):
    n = len(left)
    table = [a+b for a,b in zip(left,right,strict=True)]
    for j in range(n):
        k = max(range(j,n),key=lambda i:abs(table[i][j]))
        table[j],table[k] = table[k],table[j]
        v = table[j][j]
        require(v!=0,"singular matrix")
        table[j] = [a/v for a in table[j]]
        for i in range(n):
            if i!=j and table[i][j]:
                factor = table[i][j]
                table[i] = [a-factor*b for a,b in zip(table[i],table[j],strict=True)]
    return [row[n:] for row in table]

def reduce_grid(m,mode,claim):
    grid = m['grid']
    event = m['networks'][mode]
    nodes = [j for j in range(1,grid['nbus']+1) if j!=event['fault']]
    n = len(nodes)
    A = [[F(0)]*(2*n) for _ in range(2*n)]
    R = [[F(0)]*3 for _ in A]

    def stamp(i,j,g,b):
        if i in nodes and j in nodes:
            a,c = nodes.index(i),nodes.index(j)
            A[a][c] += g
            A[a+n][c+n] += g
            A[a+n][c] += b
            A[a][c+n] -= b

    for i,j,r,x,sh in grid["lines"]:
        if event['open']==[i,j]:
            continue
        r,x = F(r),F(x)
        g,b = r/(r*r+x*x),-x/(r*r+x*x)
        for u,v in [(i,j),(j,i)]:
            stamp(u,u,g,b+F(sh))
            stamp(u,v,-g,-b)
    for i,g,b in grid['loads']:
        stamp(i,i,F(g),F(b))
    for j,(i,x) in enumerate(grid['gen']):
        stamp(i,i,0,-1/F(x))
        if i in nodes:
            R[n+nodes.index(i)][j] -= 1/F(x)
    V = eliminate(A,R)
    Y = []
    for i,(bus,x) in enumerate(grid['gen']):
        row = []
        for j,entry in enumerate(array(array(claim,3)[i],3)):
            u,v = F(0),F(0)
            if bus in nodes:
                k = nodes.index(bus)
                u,v = V[k][j],V[k+n][j]
            y = (-v/F(x),(u-int(i==j))/F(x))
            require(tuple(map(rational,array(entry,2)))==y,"admittance mismatch")
            row.append(y)
        bound = sum((abs(g)+abs(b))*F(e) for (g,b),e in zip(row,grid['E']))
        require(bound<F(m['current_cap']),"network current")
        Y.append(row)
    return Y

def knots(law):
    if law is None:
        return [(F(0),F(0))]
    require(F(law['l'])==F(law['r'])==0,"unbounded control")
    return [(F(a),F(b)) for a,b in law['k']]

def line(curve,q):
    if q<=curve[0][0]:
        return 0,curve[0][1]
    for (x,y),(a,b) in zip(curve,curve[1:]):
        if q<=a:
            slope = (b-y)/(a-x)
            return slope,y-slope*x
    return 0,curve[-1][1]

def control(curve,z,smooth):
    l,h = z.bounds()
    if smooth:
        require(len(curve)==1 or not any(l<x<h for x,_ in curve),"Taylor at control kink")
    a,b = line(curve,(l+h)/2)
    if smooth:
        return a,point(b)
    def value(q):
        c,d = line(curve,q)
        return c*q+d
    # The benchmark curves are nondecreasing.
    return 0,span(value(l),value(h))

def validate_control(m):
    for i,cap in enumerate(m['pcap']):
        p = F(m['P'][i][0])
        s,a = knots(m['sigma'][i]),knots(m['psi'][i])
        for curve in (s,a):
            require(all(x<u and y<=v for (x,y),(u,v) in zip(curve,curve[1:])),"control order")
        require(-F(cap)<=p-s[-1][1]-a[-1][1] and p-s[0][1]-a[0][1]<=F(cap),"command ceiling")

class Equations:
    """Power as real and imaginary parts of rotating phasors."""
    def __init__(self,m,mode,Y=None):
        self.n = m['n']
        self.multi = Y is not None
        self.P = [F(v[0]) for v in m['P']]
        self.inv = [1/F(v[0]) for v in m['M']]
        self.damp = list(map(knots,m['sigma']))
        self.angle = knots(m['psi'][0])
        self.links = []
        if self.multi:
            E = list(map(F,m['grid']['E']))
            for i in range(3):
                self.P[i] -= E[i]**2*Y[i][i][0]
                for j in range(3):
                    if i!=j and any(Y[i][j]):
                        g,b = Y[i][j]
                        self.links.append((i,j,g*E[i]*E[j],b*E[i]*E[j]))
        else:
            net = m['networks'][mode]
            self.B = F(net['b0'][0])
            self.limit = F(net['ilim'][0] or 0)

    def current(self,z):
        s,c = trig(z.times(F(1,2)))
        demand = s.times(2*self.B)
        cap = self.limit
        def clip(v):
            return max(-cap,min(v,cap))
        return demand,c,span(*map(clip,demand.bounds()))*c

    def jets(self,x,h,count,domain=None):
        # Coefficient k of exp(i phase) follows by differentiating once.
        smooth = count>1
        domain = x if domain is None else domain
        laws = [control(law,z,smooth) for law,z in zip(self.damp,domain[-self.n:])]
        links = [(i,j,1,g,b) for i,j,g,b in self.links]
        extra = Z
        if not self.multi:
            slope,offset = control(self.angle,domain[0],smooth)
            if self.B:
                demand,c,clipped = self.current(domain[0])
                l,u = demand.bounds()
                if not smooth and not (-self.limit<=l and u<=self.limit):
                    extra = clipped
                elif -self.limit<=l and u<=self.limit:
                    links.append((0,None,1,0,self.B))
                else:
                    require(l>=self.limit or u<=-self.limit,"Taylor at current kink")
                    links.append((0,None,F(1,2),self.limit if l>=self.limit else -self.limit,0))
        rotations = [([],[],[]) for _ in links]
        state = [x]
        for k in range(count):
            z = state[k]
            w = z[-self.n:]
            d = [Z]+z[:2] if self.multi else [z[0]]
            power = [Z]*self.n
            for (i,j,factor,g,b),(freq,S,C) in zip(links,rotations):
                phase = (d[i] if j is None else d[i]-d[j]).times(factor)
                if k==0:
                    s,c = trig(phase)
                else:
                    freq.append(phase.times(k))
                    s = sum((p*q for p,q in zip(freq,reversed(C))),Z).times(F(1,k))
                    c = sum((p*q for p,q in zip(freq,reversed(S))),Z).times(F(-1,k))
                S.append(s)
                C.append(c)
                power[i] = power[i]+s.times(b)+c.times(g)
            if not self.multi:
                power[0] = power[0]+d[0].times(slope)+(offset+extra if k==0 else Z)
            rhs = [w[1]-w[0],w[2]-w[0]] if self.multi else [w[0]]
            for i,(a,b) in enumerate(laws):
                drive = point(self.P[i])-b if k==0 else Z
                rhs.append((drive-power[i]-w[i].times(a)).times(self.inv[i]))
            state.append([v.times(h/(k+1)) for v in rhs])
        return state

    def field(self,x):
        return self.jets(x,F(1),1)[1]

    def jac(self,x):
        J = [[Z]*5 for _ in x]
        J[0][:3] = [Z,Z,-ONE]
        J[1][2] = -ONE
        J[0][3] = J[1][4] = ONE
        for i in range(3):
            a,_ = control(self.damp[i],x[i+2],True)
            J[i+2][i+2] = point(-a*self.inv[i])
        d = [Z]+x[:2]
        for i,j,g,b in self.links:
            phase = d[i]-d[j]
            s,c = trig(point(phase.mid()))
            half = F(phase.h-phase.l,2*U)
            err = F((c.times(g)+s.times(b)).mag(),U)*half+(abs(g)+abs(b))*half*half/2
            part = (s.times(g)-c.times(b)+span(-err,err)).times(self.inv[i])
            if i:
                J[i+2][i-1] = J[i+2][i-1]+part
            if j:
                J[i+2][j-1] = J[i+2][j-1]-part
        return J

def corridor(x,multi):
    if multi:
        require(max(x[0].mag(),x[1].mag(),(x[1]-x[0]).mag())*2<3*U and
                max(v.mag() for v in x[2:])<8*U,"network envelope")
    else:
        require(x[0].mag()*2<5*U and x[1].mag()<12*U,"single envelope")

def replay(eq,x,rows,post=False,escape=False):
    schema(type(rows) is list and 0<len(rows)<=4096)
    elapsed = F(0)
    for k,row in enumerate(rows):
        dt,method,slab,end = array(row,4)
        schema(method in ("series","range"))
        h = rational(dt)
        require(0<h<=F(1,50),"step duration")
        B = box(slab,len(x))
        y = box(end,len(x))
        if escape:
            require(B[0].mag()<8*U and B[1].mag()<30*U,"escape domain")
        else:
            corridor(B,eq.multi)
        if not eq.multi and post:
            require(B[1].l>0,"nonpositive post speed")
        f = eq.field(B)
        window = span(0,h)
        for i,v in enumerate(f):
            require((x[i]+window*v).inside(B[i]),f"Picard step {k} component {i}")
        if method=="range":
            result = [a+b.times(h) for a,b in zip(x,f)]
        else:
            terms = eq.jets(x,h,9,B)
            last = eq.jets(B,h,10)[10]
            result = [sum(col,Z) for col in zip(*terms,last)]
        for i,v in enumerate(result):
            require(v.inside(y[i]),f"endpoint step {k} component {i}")
        x = y
        elapsed += h
    if not escape:
        corridor(x,eq.multi)
    return x,elapsed

def identity(n):
    return [[F(i==j) for j in range(n)] for i in range(n)]

def apply(A,v):
    return [sum((x.times(a) for a,x in zip(row,v,strict=True)),Z) for row in A]

def product(A,B):
    return list(zip(*(apply(A,col) for col in zip(*B))))

def root(eq,x):
    # Krawczyk image for x -> x - R f(x), R a rational inverse.
    mid = [point(a.mid()) for a in x]
    diff = [a-b for a,b in zip(x,mid)]
    J = eq.jac(x)
    R = eliminate([[v.mid() for v in row] for row in J],identity(5))
    RJ = product(R,J)
    for i,correction in enumerate(apply(R,eq.field(mid))):
        row = [point(int(i==j))-a for j,a in enumerate(RJ[i])]
        require(sum(v.mag() for v in row)<U,"pre contraction")
        image = mid[i]-correction+sum((v*d for v,d in zip(row,diff)),Z)
        require(image.inside(x[i]),"pre equilibrium")

def positive_definite(H):
    # Exact Schur complements of the leading entries.
    for k in range(5):
        pivot = H[k][k]
        require(pivot>0,"symmetric part")
        for i in range(k+1,5):
            for j in range(k+1,5):
                H[i][j] -= H[i][k]*H[k][j]/pivot

def matrix_product(A,B):
    return [[sum(a*b for a,b in zip(row,col,strict=True)) for col in zip(*B)] for row in A]

def terminal(eq,y,p,fault):
    keys(p,"centre radius W lam rho outer")
    c = [point(rational(q)) for q in array(p['centre'],5)]
    r = list(map(rational,array(p['radius'],5)))
    W = [list(map(rational,array(row,5))) for row in array(p['W'],5)]
    R = eliminate(W,identity(5))
    lam,rho,outer = (rational(p[k]) for k in ("lam","rho","outer"))
    require(lam>=4 and 0<rho<outer==30,"decay target")
    for a,row in zip(r,R):
        require(a>0 and a*a>=rho*sum(t*t for t in row),"ellipsoid projection")

    def projected(row):
        square = outer*sum(t*t for t in row)
        return F(math.isqrt(math.ceil(square*10**6))+1,1000)

    region = [a+span(-z,z) for a,z in zip(c,map(projected,R))]
    corridor(region,True)
    # Project each difference directly. Include the exact global amplitude cap.
    angles = [Z]+c[:2]
    proj = [[F(0)]*5]+R[:2]
    corners = []
    for i,j,g,b in eq.links:
        half = projected([a-d for a,d in zip(proj[i],proj[j])])
        s,co = trig(angles[i]-angles[j])
        err = F((co.times(g)+s.times(b)).mag(),U)*half+(abs(g)+abs(b))*half**2/2
        v = s.times(g)-co.times(b)+span(-err,err)
        cap = math.isqrt(math.ceil((g*g+b*b)*U*U))+1
        corners.append(Interval(max(-cap,v.l),min(cap,v.h)).times(eq.inv[i]).bounds())

    # A symmetric affine matrix is negative definite throughout a rectangular
    # parameter set if it is so at every vertex.
    base = [[F(0)]*5 for _ in c]
    base[0][2]=base[1][2]=F(-1)
    base[0][3]=base[1][4]=F(1)
    for i in range(3):
        a,_ = control(eq.damp[i],region[2+i],True)
        base[2+i][2+i] = -eq.inv[i]*a
    for mask in range(1<<len(corners)):
        J = [row[:] for row in base]
        for k,(i,j,g,b) in enumerate(eq.links):
            v = corners[k][(mask>>k)&1]
            if i:
                J[2+i][i-1] += v
            if j:
                J[2+i][j-1] -= v
        A = matrix_product(matrix_product(W,J),R)
        positive_definite([[-A[i][j]-A[j][i]-(2*lam if i==j else 0)
                            for j in range(5)] for i in range(5)])

    def square(v):
        return sum(F(t.mag(),U)**2 for t in apply(W,v))

    def level(z):
        return square([a-b for a,b in zip(z,c)])

    require(square(eq.field(c))<lam*lam*rho,"centre residual")
    require(level(y)<rho,"capture")
    for row in fault:
        require(level(box(row[2],5))<outer,"clearing window")

def energy(d,aware):
    """Potential evaluated only on a single smooth branch of the primitive."""
    s,c = trig(d.times(F(1,2)))
    lo,hi = s.bounds()
    I = F(6,5)
    if -I<=4*lo and 4*hi<=I:
        potential = (s*s).times(4)
    else:
        require(4*lo>=I or 4*hi<=-I,"primitive kink")
        potential = (s if lo>0 else -s).times(2*I)-point(I*I/4)
    if aware and d.h>point(F(13,20)).h:
        require(d.l>=point(F(29,20)).h,"primitive ramp")
        potential = potential+(d-point(F(21,20))).times(F(8,25))
    return potential-d.times(F(4,5))

def initial_single(doc,x,eq):
    expected = ([(F('.65'),F(0)),(F('1.45'),F('.32'))] if doc['model']['name']=='aware'
                else [(F(0),F(0))])
    require(eq.angle==expected and eq.limit==F('1.2') and eq.B==2 and
            eq.inv==[100] and eq.P==[F('.8')],"single-machine parameters")
    require(F(doc['model']['networks']['fault']['b0'][0])==0 and
            doc['model']['networks']['pre']==doc['model']['networks']['post'] and
            eq.P[0]>eq.angle[-1][1],"fault comparison")
    require(4*trig(point(F(13,40)))[0].l>eq.limit*U,"current kink location")
    d,w = x
    lo,hi = d.bounds()
    require(F(2,5)<lo<hi<F(21,50) and w.mag()==0,"initial state")
    require(trig(point(lo))[0].h*5<2*U<trig(point(hi))[0].l*5,"initial root")
    require(eq.current(d)[0].mag()*5<6*U,"initial clipping")
    # cos(delta*)=sqrt(21)/5. Check the quadratic's real part and radicand.
    a = line(eq.damp[0],F(0))[0]*eq.inv[0]/2
    require(rational(doc["real"])==-a==-2 and eq.B*eq.inv[0]/5==40 and
            doc['imag2']=="40*sqrt(21)-4" and 40*40*21>4**2,"eigenvalue identity")

def safe(doc,x,tip,y,eq):
    proof = doc['proof']
    keys(proof,"level left right epsilon")
    aware = doc['model']['name']=='aware'
    l,r,C,eps = (rational(proof[k]) for k in ('left','right','level','epsilon'))
    require(l==-1 and r==(F('2.31') if aware else F('1.67')) and
            eps==F(1,100000) and C==(F('.3906') if aware else F('.083')),"terminal specification")
    # The clipped branch is I cos(d/2). Its minimum on each positive
    # subinterval is at the right endpoint. Before clipping 2 sin(d) increases.
    I,P,M = F('1.2'),F('.8'),F('.01')
    edge = F('1.45') if aware else r
    for angle,offset in ((edge,0),(r,F('.32') if aware else 0)):
        s,c = trig(point(angle/2))
        require(4*s.l>I*U and I*c.l+offset*U>P*U,"restoring sign")
    require(4*trig(point(F(1,2)))[0].l>I*U,"kink before one")
    # g = export + angle control - P, |g| < 3, |g'| <= 12/5.
    # Sector bounds on sigma(w)/w throughout the speed corridor.
    law = eq.damp[0]
    for q in [-12,12]+[u for u,v in law if -12<u<12]:
        a,b = line(law,q)
        require(F(1,30)<=(a*q+b)/q<=F(1,20),"damping sector")
    require(line(law,F(0))[1]==0 and
            eps*(F(12,5)+F(1,20)**2/(2*M))<F(1,30),"strict Lyapunov derivative")
    for d in (l,r):
        require(energy(point(d),aware).l > U*(C+9*eps*eps/(2*M)),"angle wall")
    floor = F(energy(x[0],aware).l,U)
    require(floor+M*72-36*eps>C,"speed wall")
    d,w = y
    require(tip[0].l>x[0].h and d.l>tip[0].h and d.h<r*U and w.l>0,"comparison domain")
    require(eq.current(tip[0])[0].l>I*U,"saturation not reached")
    require(F(energy(d,aware).h,U)+M*F(w.mag(),U)**2/2+eps*3*F(w.mag(),U)<C,
            "terminal sublevel")
    # For 0 <= w <= w_end at d_end, V increases with w. An earlier
    # turn has V=potential(d_turn) <= potential(d_end).
    require(energy(point(2),True).h<F('.3906')*U,"strict enlargement witness")
    require(F('.083')+F('.32')*(F('1.67')-F('1.05')+12*eps)<F('.3906'),"region nesting")

def slip(doc,x,y):
    p = doc['proof']
    keys(p,"barrier speed")
    b,v = rational(p["barrier"]),rational(p["speed"])
    require(trig(point(F(355,113)))[0].h<0,"pi upper bound")
    require(b==F('6.7') and v==10 and b>x[0].bounds()[1]+2*F(355,113),"pole-slip barrier")
    require(y[0].l>b*U and y[1].l>v*U,"escape not proved")

def verify(doc):
    schema(type(doc) is dict and type(doc.get('model')) is dict)
    m = doc['model']
    name = m.get('name')
    schema(type(name) is str and name in PROBLEMS)
    raw = json.dumps(m,sort_keys=True,separators=(',',':')).encode()
    require(hashlib.sha256(raw).hexdigest()==PROBLEMS[name],"changed benchmark")
    multi = m['n']==3
    keys(doc,"model claim T x0 fault post proof angle speed "+("admittance" if multi else "real imag2"))
    claim = doc['claim']
    schema(claim in (("RIDE",) if multi else ("SAFE","UNSAFE")))
    require((rational(doc['angle']),rational(doc['speed']))==((F('1.5'),8) if multi else (F('2.5'),12)),
            "corridor specification")
    validate_control(m)
    x = box(doc['x0'],5 if multi else 2)
    if multi:
        keys(doc['admittance'],"pre fault post")
        equations = {k:Equations(m,k,reduce_grid(m,k,v)) for k,v in doc['admittance'].items()}
        root(equations["pre"],x)
    else:
        equations = {k:Equations(m,k) for k in ("fault","post")}
        initial_single(doc,x,equations['post'])
    tip,t = replay(equations['fault'],x,doc['fault'])
    require(rational(doc['T'])==t,"fault duration")
    y,duration = replay(equations['post'],tip,doc['post'],True,claim=="UNSAFE")
    if multi:
        require(t==F(3,50),"contingency duration")
        terminal(equations['post'],y,doc['proof'],doc['fault'])
    elif claim=="SAFE":
        safe(doc,x,tip,y,equations['post'])
    else:
        slip(doc,x,y)
    return dict(model=name,claim=claim,T=str(t),end=str(t+duration),
                **({"clearing_from":"0","decay":doc["proof"]["lam"]} if multi else {}),
                steps=len(doc['fault'])+len(doc['post']))

def read_file(path):
    with open(path,"rb") as stream:
        data = stream.read(4_000_001)
    schema(len(data)<=4_000_000)
    try:
        doc = json.loads(data.decode('ascii'),object_pairs_hook=unique,
                         parse_float=reject_token,parse_constant=reject_token)
    except (ValueError,RecursionError):
        raise BadData("malformed JSON") from None
    return verify(doc)

def run(args):
    args = [a for a in args if a!='--json']
    schema(len(args)==1)
    if args[0]!='--all':
        return [read_file(args[0])]
    folder = (__file__.rsplit('/',1)[0]+'/' if '/' in __file__ else '')+'certificates/'
    results = []
    for key in SUITE:
        result = read_file(folder+key+'.json')
        require(key==result['model']+('' if result['claim']=='RIDE' else '_'+result['claim'].lower()),
                "mislabeled benchmark")
        results.append(result)
    a,b,c,d = [F(r['T']) for r in results[:4]]
    require(0<a<b<c<d and max(b-a,d-c)<=F(1,1000),"bracket order or width")
    return results

def main():
    try:
        records = run(sys.argv[1:])
        code,out = 0,dict(status="ACCEPT",certificates=records)
        if '--all' in sys.argv:
            out['gain_percent_gt'] = str(100*(F(records[2]['T'])/F(records[1]['T'])-1))
    except BadProof as err:
        code,out = 1,dict(status="MATH_REJECT",error=str(err))
    except BadData as err:
        code,out = 2,dict(status="SCHEMA_REJECT",error=str(err))
    except Exception as err:
        code,out = 3,dict(status="EXEC_ERROR",error=type(err).__name__)
    print(json.dumps(out,sort_keys=True,separators=(',',':')))
    return code

if __name__=="__main__":
    sys.exit(main())
