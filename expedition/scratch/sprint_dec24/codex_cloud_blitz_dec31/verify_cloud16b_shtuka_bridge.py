from itertools import permutations, product

def check(c):
    if not c:
        raise RuntimeError("check failed")

def paths(*legs):
    z = (0,)*len(legs[0])
    states = {z}
    for leg in legs:
        states = {w for v in states for p in permutations(leg)
                  if min(w := tuple(a+b for a,b in zip(v,p))) >= 0}
    return z in states

u,v,w = (0,1),(-1,1),(-1,0)
check(paths(u,v,v,w))
check(not paths((0,2),v,(-2,0)))
check(not paths(u,(-2,2),v,w))

def det(rows):
    if not rows:
        return 1
    return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in rows[1:]])
               for i,x in enumerate(rows[0]) if x)

def base(d):
    return [tuple(int(i==j) for j in range(d)) for i in range(d)]

def plus(x,y):
    return tuple(a+b for a,b in zip(x,y))

def mat(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)

def crossed(x,y):
    a,b=x[:4],x[4:]
    c,d=y[:4],y[4:]
    return plus(mat(a,c),mat(b,d))+plus(mat(a,d),mat(b,c))

def quad(x,y):
    a,b=x
    c,d=y
    return (a*c,a*d+b*c+b*d)

def group(x,y):
    a,b=x
    c,d=y
    return (a*c+b*d,a*d+b*c)

# Ordered basis, first half short
def flag(q,B,mul,tr):
    h=len(B)//2
    G=[[tr(mul(x,y)) for y in B] for x in B]
    check(G==list(map(list,zip(*G))) and det(G)%q in (1,q-1))
    check(det(B)%q in (1,q-1))
    for x,y in product(B[:h],repeat=2):
        check(tr(mul(x,y))%q==0)
        for z in B[:h]:
            check(tr(mul(mul(x,y),z))%q==0)

P=[2,3,5,7,11]
def squares(p):
    return {x*x%p for x in range(p)}
check(-311%8==1 and all(-311%p for p in P))
check([(-311%p in squares(p)) for p in P[1:]]==[True]*3+[False])
a,b,c=-4,-1,-3
D=a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
check(D==-1207 and all(D%p for p in P))
check([sum((x**3+a*x*x+b*x+c)%p==0 for x in range(p))
       for p in P]==[0,1,1,3,0])
I=(1,0,0,1)
r,s=(0,-1,1,-1),(0,1,1,0)
t=mat(r,s)
H=[r,s,t,I]
check(mat(mat(r,r),r)==mat(s,s)==mat(t,t)==I)
check(t!=mat(s,r) and abs(det(H))==3)
check(mat(s,mat(r,s))==mat(r,r) and mat(r,r)[0]%13!=0)
Z=(0,)*4
check(abs(det([x+Z for x in H]+[Z+mat(x,r) for x in H]))==9)
flag(13,base(8),crossed,lambda x:x[4]+x[7])
for g in H:
    inv=mat(r,r) if g==r else g
    for x in base(8):
        y=crossed(crossed(Z+g,x),Z+inv)
        check((y[4:]==Z)==(x[4:]==Z))
        check(crossed(crossed(Z+inv,y),Z+g)==x)

# F2[C2], bits in order 1,g
check((-2)%3 in squares(3) and (-2)%5 not in squares(5))
spaces=[{0},{0,1},{0,2},{0,3},set(range(4))]
def count(low=True,short=True,bad=False):
    def image(x):
        i,j=x%2,x//2
        return (i^j,i^j) if bad else (j,i)
    return sum((not low or len(set(map(image,B)))<=2)
               and (not short or 1 in B) for B in spaces)
check([count(),count(False),count(True,False),count(bad=True)]==[1,2,4,2])
flag(2,base(2),group,lambda x:x[1])
flag(25,base(2),quad,lambda x:x[1])
E,F,G,J=base(4)
flag(2,[I,F,G,J],mat,lambda x:x[0]+x[3])

# Exhaust M2(F2) at both scalar degrees
for k,size in [(-1,1),(0,4),(1,16)]:
    def ok(x,L):
        for i,y in enumerate([I,F,G,J]):
            z=mat(y,x)
            if k+i//2<L and (z[0]+z[3])%2:
                return False
        return True
    X=list(product(range(2),repeat=4))
    check(sum(ok(x,1) for x in X)==size)
    if k==0:
        check(all(ok(x,0) for x in X))
        check(all(ok(x,1)==(x[0]==x[3] and x[2]==0) for x in X))

def formulas(x,y):
    a,b=x[:2]
    e,f=y[:2]
    if len(x)==2:
        p,q,z=a*e,b*f,(a+b)*(e+f)
        yield (p,z-p)
        yield (p+q,z-p-q)
    else:
        c,d=x[2:]
        g,h=y[2:]
        A=(a+d)*(e+h)
        B=(c+d)*e
        C=a*(f-h)
        D=d*(g-e)
        L=(a+b)*h
        M=(c-a)*(e+f)
        N=(b-d)*(g+h)
        yield (A+D-L+N,C+L,B+D,A-B+C+M)

for n in (2,4):
    for x,y in product(base(n),repeat=2):
        fs=(quad,group) if n==2 else (mat,)
        for f,z in zip(fs,formulas(x,y),strict=True):
            check(f(x,y)==z)

# Split M2[C2] and interpolate modulo 13
for x,y in product(base(8),repeat=2):
    def at(a,t):
        return plus(a[:4],tuple(t*b for b in a[4:]))
    P,M=(next(formulas(at(x,t),at(y,t))) for t in (1,-1))
    out=tuple(7*(p+t*m)%13 for t in (1,-1) for p,m in zip(P,M))
    check(out==crossed(x,y))

# Tensor squared lengths
weights=[0]*4+[1]*4
check([sum(4**(i+j)<=4**k for i,j in product(weights,repeat=2))
       for k in range(3)]==[16,48,64])

for h,R in [(1,2),(1,3),(2,7),(4,14)]:
    check(2*h<=R<=4*h*h-2*h+1)
    if h<=2:
        check(4*(h-1)**2-2*(h-1)+1<R)
    for n in range(1,5):
        dp={0:0}
        m=2*((R+n-1)//n)
        for i in range(1,m+1):
            nxt={}
            for a,v in dp.items():
                for b in range(1<<n):
                    if a!=b:
                        gain=(b & ~a).bit_count()
                        nxt[b]=max(nxt.get(b,0),v+gain)
            dp=nxt
            check((dp.get(0,0)>=R)==(i==m))
print("OK")
