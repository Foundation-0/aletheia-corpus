# verify_cloud6_folded_seam.py  (Python 3.9+)
from fractions import Fraction as F
from bisect import bisect_right
from math import lcm

def check(test):
    if not test:
        raise ArithmeticError("certificate failed")

q, c = F(1,2), F(2,3)
b, g, j, H = F('1.22'), F('-.163'), F('.12'), F('.234')
a, ap, k = F('-.30'), F('-.25'), F('1.9')
l, h = F('-.014'), F('.006')
r, rate = 2*h-l, F(580733,1000000)
A, B = -g/6, q-b/6
L0, c0 = 1-2*(B-A), 3*q-2*B
cut, x0 = 2*(L0-H+j), c-2*(A+j)-L0
kap = c-x0-c0
beta = (q-kap)/2
lo, J, D, p = F('-.55'), q/(b-g), q/b, (q+2*h)/b

m = lambda x: max(g*x/2, min(b*x/2-q/2, 0))
C = lambda x: min(q+b*x/2, 3*q/2)
L = lambda t: L0-2*(b-g)*t
U = lambda t: (1+L(t))/2
X = lambda t,u: x0+2*b*t+u
E = lambda u: ap+k*u
Y = lambda t,u: 2*(c0-2*b*t-u)-c/2
Z = lambda u: k-a-ap-2*k*u
d = lambda t: (X(t,0)-a)/(k-1)
T = lambda t: (q+g*X(t,0)-b*ap)/(b*k-g)
w = lambda t: (Z(0)-Y(t,0))/(2*k-2)

# Affine geometry and switch ordering.
check(g*p/2 <= l and cut == F('.694') and a < ap)
for t in (l,r):
    check(0 < d(t) < T(t) < L(t) < q < w(t) < cut < U(t) < 3*q/2)
    check(X(t,T(t)) < J < E(T(t)) < D and E(L(t)) < 1)
    check(lo < Z(U(t)) < Y(t,L(t)) < 1)
    check(X(t,d(t)) == a+k*d(t) and Y(t,w(t)) == Z(w(t)))
    check(g*X(t,T(t)) == b*E(T(t))-q)
    check(2*(B-2*A-j+b*t) == -c0+2*b*t+q+2*beta)
    check(0 < B-2*A-j+b*t < B-2*A-j+b*t+U(t)/2 < F('.6'))
    check(-F('.1') < q-B-H+b*t < q-A-j+g*t < F('.4'))
for t in (l,h):
    check(A-2*g*t < j-2*g*t < H-2*b*t < B-2*b*t < q)

# Generate a proposed spline by rounded integer iteration.
# The separate rational verification below is authoritative.
N, V = 1200, 10**13
x = sorted({F(i,N) for i in range(int(lo*N),int(p*N)+1)}
           | {p,J,D,(p-c)/b,(c-p)/(2*b)})

def propose():
    y = [c+b*t if t<0 else max(-c/2,c-2*b*t) for t in x]
    z = [2*m(t)-c/2 for t in x]
    scale = lcm(*(t.denominator for t in x+y+z+[c]))
    Xs, ys, zs = [[int(scale*t) for t in row]
                  for row in (x,y,z)]
    v = [V]*len(x)

    def integ(t):
        i = bisect_right(Xs,t)-1
        s = t-Xs[i]
        if i == len(x)-1:
            return S[i]+2*s*V
        return (S[i]+2*s*v[i]
                +s*s*(v[i+1]-v[i])//(Xs[i+1]-Xs[i]))

    for _ in range(180):
        S = [0]
        for i in range(len(x)-1):
            S.append(S[-1]+(Xs[i+1]-Xs[i])*(v[i]+v[i+1]))
        top = 3*integ(int(scale*c))
        v = [((2*integ(u) if t<0 else top-integ(u))-2*integ(z0)
              -8*scale*2500000)*rate.denominator//(8*scale*rate.numerator)
             for t,u,z0 in zip(Xs,ys,zs)]
    return [F(t,V) for t in v]

v = propose()
check(0 < v[0] and v[-1] <= 1
      and all(i<=j for i,j in zip(v,v[1:])))

# Exact first, second and third primitives of the spline.
# There is an upward jump to 1 at the activation point p.
def advance(old,s,y,z):
    f,G,K = old
    return (f+s*(y+z)/2,
            G+s*f+s*s*(2*y+z)/6,
            K+s*G+s*s*f/2+s**3*(3*y+z)/24)

S = [(0,0,0)]
for i in range(len(x)-1):
    S.append(advance(S[-1],x[i+1]-x[i],v[i],v[i+1]))

def P(t,n=1):
    check(lo<=t<=1)
    i = bisect_right(x,t)-1
    s = t-x[i]
    y = v[i] if t<p else F(1)
    z = y+s*(v[i+1]-y)/(x[i+1]-x[i]) if t<p else y
    return z if n==0 else advance(S[i],s,y,z)[n-1]

def R0(t):
    return P(c+b*t)/2 if t<0 else (3*P(c)-P(max(-c/2,c-2*b*t)))/4

def W0(t):
    return P(2*m(t)-c/2)/2

# Negative intervals use tangent minus chord.
# Positive intervals use concavity and endpoint checks.
ordinary = 1
for i,(u,z) in enumerate(zip(x,x[1:])):
    mid = (u+z)/2
    for t,y in [(u,v[i]),(z,v[i+1])]:
        val = R0(mid)+b*P(c+b*mid,0)*(t-mid)/2 if u<0 else R0(t)
        ordinary = min(ordinary,val-W0(t)-rate*y)

check(ordinary > F(1,10**7))

# Each branch is (left,right,const,coefficient,slope,intercept).
R = [(lo,0,0,q,b,c),
     (0,D,3*P(c)/4,-q/2,-2*b,c),
     (D,1,R0(D),0,1,0)]
W = [(lo,J,0,q,g,-c/2),
     (J,D,0,q,b,-F(5,6)),
     (D,1,W0(D),0,1,0)]

# First and second primitives of R or W.
def prim(rows,t):
    check(lo <= t <= 1)
    I = G = F(0)
    for u,v0,f,h0,s,y in rows:
        if t<=u:
            break
        e = min(v0,t)-u
        G += I*e+f*e*e/2
        I += f*e
        if h0:
            i0,i1 = s*u+y,s*(u+e)+y
            G += h0*((P(i1,3)-P(i0,3))/s**2-e*P(i0,2)/s)
            I += h0*(P(i1,2)-P(i0,2))/s
    return I,G

# Mean of the first primitive along an affine argument.
def avg(rows,f):
    u,v0 = f(l),f(r)
    i,G = prim(rows,u)
    return i if u==v0 else (prim(rows,v0)[1]-G)/(v0-u)

def K(f):
    return avg(R,f)-avg(W,f)

xd, xt, xl = [lambda t,F0=F0: X(t,F0(t)) for F0 in (d,T,L)]
el, et = (lambda t:E(L(t))), (lambda t:E(T(t)))

def part(rows):
    return (avg(rows,xd)-avg(rows,lambda t:a))/k

# Integrated low-sheet contribution before the Jacobian factor.
low = (part(R)+avg(R,xl)-avg(R,xd)
       +(avg(R,el)-avg(R,lambda t:ap))/k
       -2*(part(W)+avg(W,xt)-avg(W,xd)
           +(avg(W,el)-avg(W,et))/k))

# The high cutoff lies strictly below U throughout the seam.
sw = K(lambda t:Z(w(t)))
high = (K(lambda t:Y(t,L(t)))-sw
        +(2*sw-K(lambda t:Z(U(t)))-K(lambda t:Z(cut)))/(2*k))

def restricted(v0,s):
    y,z = 2*v0-4*s*l-c/2,2*v0-4*s*h-c/2
    return (P(z,2)-P(y,2))/(2*(z-y))

terms = [
    (P(c+2*l)-P(-c/2+2*l))/2,
    (P(c-4*r)-P(-c/2-4*l))/4,
    (h-l)*(restricted(H,b)-restricted(j,g))/rate,
    (r-l)*(low+high)/(2*rate**2)
]

surplus = sum(terms)-rate
check(surplus > F(1,10**6))

print("rate, cells, residuals x10^12 floored",
      rate,len(x)-1,ordinary*10**12//1,surplus*10**12//1)
print("terms x10^12, floored", [s*10**12//1 for s in terms])

# Rational logarithms with rigorous geometric tail bounds.
def logbounds(x):
    z = (x-1)/(x+1)
    s = sum(2*z**i/i for i in range(1,40,2))
    return s,s+2*z**41/(41*(1-z*z))

def certify(t,lower,upper):
    a1,a2 = logbounds(1/t)
    b1,b2 = logbounds(F(2))
    check(F(lower)**2*b2 < 8*a1 and 8*a2 < F(upper)**2*b1)
    print(t,lower,upper)

check(rate>F(3629,6250))
certify(F(3629,6250),'2.50484990840','2.50484990842')
certify(rate,'2.50448090869','2.50448090870')

# Independent integer-only power comparison.
check(1000000**42654 < (580733**42654 << 33443))
check(8*33443*10**12 < 2504481**2*42654)

# Exact finite stress test. Read the low digits first.
def test(Q,size,copies,offset):
    scores = {}
    labels = set()

    def digits(n,M):
        for z in range(n,M*Q,M):
            yield z,F(z,M*Q)

    def sq(t):
        return (t+F(1,8))**2

    # Current unread input i is mul*raw + add + beta_i*memory.
    def visit(n,M,left,total,mul=1,add=0,memory=0,
              state=1,forced=None,path=()):
        wt = F(1,256**(size-left))
        big = left>=4 and state>=p and forced is None
        u0,u1 = forced or ((l,3*q/2+h) if big else (m(state),C(state)))

        for z,raw in digits(n,M):
            raw = mul*(raw+(offset if left==size else 0))+add+beta*memory

            if left==1:
                if F('.08') < raw%1 < F('.12'):
                    score = total+wt*sq(raw%1)
                    if M*Q==Q**(size*copies):
                        scores[z]=score
                        labels.update(path)
                    else:
                        visit(z,M*Q,size,score,path=path)
                continue

            t = u0+(raw-u0)%1
            if not u0<t<u1 or t==u0+q:
                continue
            value = total+wt*sq(t)

            if big and t in (q+r,3*q/2+l):
                continue

            if big and q+l<t<q+r:
                s = t-q
                for zz,raw2 in digits(z,M*Q):
                    v = mul*raw2+add+beta*kap*memory
                    u = (c0-2*b*s+2*v-q-beta*(c-4*s))%1
                    e = (2*(v+beta*(c+2*s)-B+2*A+j-b*s)-u)%2

                    check(e in (0,1))
                    if not 0<u<U(s) or u==L(s) or (e and u>=cut):
                        continue

                    if u<L(s):
                        xx = X(s,u)
                        states = (min(a+k*u,xx),E(u))
                        limits = (max(map(m,states)),C(states[int(e)]))
                        sig,off,parent = 1,0,c+2*s
                    else:
                        xx = Y(s,u)
                        y = min(Z(u),xx)
                        limits = (m(y),C(y))
                        sig,off,parent = -2,q,c-4*s

                    mem = sig*kap**2*memory+kap*parent+xx
                    visit(zz,M*Q*Q,left-2,value+wt*sq(u)/256,
                          sig*mul,sig*add+off,mem,1,limits,
                          path+((int(e),sig),))
                continue

            sig,off,y = ((1,0,2*t-c/2) if t<u0+q
                         else (-2,q,4*c-4*t))
            restrict = big and t>3*q/2+l
            s = t-3*q/2
            limits = (j-2*g*s,H-2*b*s) if restrict else None

            visit(z,M*Q,left-1,value,sig*mul,sig*add+off,
                  sig*kap*memory+y,y,limits,
                  path+(('restricted' if restrict else sig),))

    visit(0,1,size,0)

    # Exhaust all possible proper triples within the accepted set.
    triples = [(i,y,2*y-i) for i in scores for y in scores
               if i<y and 2*y-i in scores]

    check(all(scores[i]+scores[z]>2*scores[y]
              for i,y,z in triples))

    gap = min(scores[i]+scores[z]-2*scores[y]
              for i,y,z in triples)

    # Select a guaranteed AP-free height bin.
    bins = {}
    for i,f in scores.items():
        bins.setdefault((2*f)//gap,set()).add(i)

    G = max(bins.values(),key=len)
    start = len(G)
    check(all(2*y-i not in G for i in G for y in G if i<y))

    # Optional finite greedy extension, followed by a fresh AP check.
    for y in sorted(scores,key=scores.get):
        if all(2*y-i not in G and 2*i-y not in G for i in G):
            G.add(y)

    check(all(2*y-i not in G for i in G for y in G if i<y))
    check({'restricted',(0,1),(0,-2),(1,1),(1,-2)} <= labels)

    print(Q**(size*copies),len(scores),len(triples),start,len(G))

test(19,4,1,F(1,60))
test(7,4,2,F(1,16))
