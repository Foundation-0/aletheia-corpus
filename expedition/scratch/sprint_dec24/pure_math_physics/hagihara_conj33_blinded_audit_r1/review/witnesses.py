"""Reconstruct the inputs in CLAIMS_SPEC from shifted powers, compare as functions,
use the orders directly, and propagate rows of the fundamental solution matrix.
No imported project code. Run with the read-only snapshot directory as argument.
"""
from fractions import Fraction as F
from math import comb, isqrt
from itertools import product
from collections import Counter
from pathlib import Path
import json,sys

def test(b,*info):
    if not b: raise ArithmeticError('FAIL '+repr(info))
def sign(x):return int(x>0)-int(x<0)
def root(x):
    x=F(x)
    q=F(isqrt(x.numerator),isqrt(x.denominator))
    return q if q*q==x else None
def surd(x,y,d):
    # Sign of x+y sqrt(d), including irrational coefficients, no floating operations.
    test(d>=0,'domain')
    if not d or not y:return sign(x)
    if not x or sign(x)==sign(y):return sign(y)
    return sign(x)*sign(x*x-d*y*y)
def dot(c,v):return sum(a*b for a,b in zip(c,v,strict=True))
def ev(c,n):return sum(z*n**i for i,z in enumerate(c))
def trans(c,b):
    return [sum(comb(i,j)*b**(i-j)*z for i,z in enumerate(c) if i>=j) for j in range(len(c))]
def no_natural_root(c):
    # A positive or negative Taylor expansion on [m,infinity), direct checks below m.
    for m in range(1000):
        r=trans(c,m)
        test(r[0]!=0,'natural root',m,c)
        if all(x*r[0]>=0 for x in r): return m
    raise ArithmeticError('missing tail bound')

class Shifted:
    # f(x) = slope*x + sum(c[j]/(x+b)**j for j>=0)
    def __init__(self,*c,b=1,slope=0):
        self.c=list(map(F,c))
        self.b=F(b)
        self.slope=F(slope)
        test(self.b>0)
    def __call__(self,n):
        return self.slope*n+sum(v/(n+self.b)**j for j,v in enumerate(self.c))
    def jet(self):
        return [self.slope,self.c[0]]+[sum((v*comb(i-1,j-1)*(-self.b)**(i-j)
                  for j,v in enumerate(self.c) if 1<=j<=i),F(0)) for i in range(1,5)]
    def compare(self,rf,jet):
        num,den=([F(t) for t in rf[k]] for k in ('num','den'))
        # Cross multiply: enough distinct evaluation points prove a polynomial identity.
        m=len(self.c)-1
        limit=max(m+len(num)-1,m+len(den)-1+int(bool(self.slope)))
        no_natural_root(den)
        for i in range(limit+1): test(self(i)*ev(den,i)==ev(num,i),'different rational input',i)
        j=self.jet()
        start=int(not self.slope)
        test(jet==dict(top=1-start,coeffs=list(map(str,j[start:]))),'jet',jet,j)
        return num
R=Shifted
base=F(-1,3)
omega=F(1,27)
a=R(base,0,'1/9')
b=R(base,0,'-1/9')
c=R(base,0,'-1/18')
h=R(1,-3)
inputs={
 'W1': (a,R(omega,0,'-1/27','-1/9'),3,-3),
 'W1c':(a,R(omega,0,'-1/27','1/9'),3,None),
 'W2': (b,R(omega,0,'1/27'),3,-3),
 'W2c':(b,R(omega,0,'1/27','2/27'),3,None),
 'W3': (c,R(omega,0,'1/54'),3,-3),
 'W4': (c,R(omega,0,'-1/54'),3,-2),
 'W5': (c,R(omega,'-1/54'),3,-1),
 'W6': (c,R('1/54'),3,0),
 'W7': (R('-5/16'),R('25/864',0,'-1/64'),1,-2),
 'W8': (R(0,1),R('-4/27',-1),1,-1),
 'W9': (h,R(-1,3,-1),1,-2),
 'W10':(h,R(-1,'5/2'),1,-1),
 'W11':(R(base,1),R(omega,-1,b='1/2'),2,-1),
 'W12':(R(base),R(-1,slope=-1),3,1),
 'W13':(h,R(-2),1,0),
 'W14':(R(base,0,'2/9',b=3),R(omega,0,'-2/27','-4/27',b=3),3,None)}
# Compare descending coefficients through the last power strictly greater than -d.
# These are the signs of the infinite limits after multiplying by x^d if nonzero.
def first(seq):return next((sign(x) for x in seq if x),0)
def admissible(p):
    lead,p0,p1,p2=p[:4]
    return first([lead,p0-base,p1,p2+F(1,9)])>=0 and first([lead,p0-1,p1+2])<0
def classify(p):
    _,p0,p1,p2,p3,_=p
    if not admissible(p):return None
    if p0>base:
        d=1+3*p0
        # Each coefficient of R is x + y sqrt(d), reducing sqrt(d)^2=d.
        # r0=(1-3d-2d sqrt(d))/27. Write a+p0+p1=u+sqrt(d)/3.
        u=F(1,3)+p0+p1
        rp=[(0,0),((1-3*d)/27,-2*d/27),(-p1/3,-p1/3),
            (-p2/3-u/6,-p2/3-(u*u+d/9)/(4*d))]
        return 1,d,rp
    if p1>0:return 2,F(0),[(0,0),(omega,0),(-p1/3,0)]
    d=(1+9*p2)/3
    return 3,d,[(0,0),(omega,0),(0,0),(-p2/3,0),(-(p2+p3)/3,-2*d/27)]
def order(p,q):
    branch,d,rp=classify(p)
    for i,(x,y) in enumerate(rp):
        s=surd(q[i]-x,-y,d)
        if s:return 1-i if s<0 else None
    return None
def lead(seq):
    return next((1-i,x) for i,x in enumerate(seq) if x)
def show(x):
    if type(x)==list:return list(map(str,x))
    if type(x)==int:return x
    return str(x)
def data(p,q,j,o):
    _,p0,p1,p2,p3,_=p
    _,q0,q1,q2,q3,_=q
    s=root(1+3*p0)
    a=(1+s)/3
    k=3-1/a
    r=a**3-a*a-p0*a
    _,d,rp=classify(p)
    D='holds'
    if o is not None:
        x,y=rp[1-o]
        D=q[1-o]-x-(y*root(d) if y and root(d)!=None else 0)
        if y and root(d)==None:D=str(D)+' + '+str(-y)+' sqrt('+str(d)+')'
    if o==1:
        test(q[0:2]==[-1,-1] and all(t==0 for t in q[2:]) and p==[0,base,0,0,0,0],'tail')
        return 'qinf',dict(L=5,N=4),D
    if o==0:
        test(q0<r and -p0**3>q0,'Lemma P')
        return 'poinc',dict(q0=q0,r0=r,chi_m_p0=-p0**3-q0),D
    if j==1:
        b=a*p2+(a+p0+p1)**2/(4*s)
        test([x+y*s for x,y in rp]==[0,r,-a*p1,-b],'surd representation')
        out=dict(a=a,k=k,r0=r)
        if o==-2:
            al=(a*p2+q2)/a**3
            be=p1/a**2
            disc=(k+be)**2+4*k*al
            test(a*p1+q1==0 and q2+b==D and disc<0,'Euler')
            out.update(alpha2=al,b=b,beta1=be,disc=disc,q2_plus_b=q2+b)
            if a==1:out['gap']=(2+p1)/4-(1+p1)/2
            return 'ii1e',out,D
        al=(a*p1+q1)/a**3
        test(al<0 and al*a**3==D,'sqrt')
        out.update(alpha1=al,kappa=-al)
        if a==1:out['gap']=(F(1,4)+p1/4-3*al/8)-(F(1,4)+p1/2-al/4)
        return 'ii1r',out,D
    if o in (-1,-2):
        be,bv=lead([9*z+3*int(i==1) for i,z in enumerate(p)])
        ae,av=lead([9*z+27*w+2*int(i==1) for i,(z,w) in enumerate(zip(p,q))])
        test(ae==o and av==27*D<0 and 3*be<2*o,'cube')
        return 'cube',dict(A_lead=av,B_lead=bv,B_order=be,e=ae,QmR_lead=D),D
    al=9*p3+27*q3
    C=9*p2+al
    S=1+9*p2
    phi=[-al,2-9*p2,F(-3),F(1)]
    disc=4*S**3-27*C**2
    test([q0,q1,q2]==[omega,0,-p2/3],'Euler contact')
    test((C<0 and disc<0)==(o==-3),'radical sign')
    out=dict(C=C,alpha3=al)
    if o is None:
        if disc==0:
            t=root(S/3)
            c3=(p2+p3)/3+2*t**3/27
            test([p2,p3,q2,q3,S,t,al,C,c3,q3+c3,q[-1]]==list(map(F,
                  ['2/9','-4/3','-2/27','8/27',3,1,-4,-2,'-8/27',0,'-2/3'])),'W14')
            test(phi==[4,0,-3,1] and all(ev(phi,i)==(i+1)*(i-2)**2 for i in range(4)),'W14 split')
            D='-2/3 x^-4 (ignored)'
        return 'hold3',out,D
    out.update(Phi=phi,s=S,disc=disc)
    return 'euler3',out,D
def orbit(name,P,Q,start):
    rows=[(1,0,0),(0,1,0),(0,0,1)]
    def volume():
        x,y,z=rows[-3:]
        return sum(x[j]*(y[j-2]*z[j-1]-y[j-1]*z[j-2]) for j in range(3))
    det=F(1)
    for i in range(300):
        rows.append(tuple(u*Q(i)+v*P(i)+w for u,v,w in zip(*rows[-3:])))
        det*=Q(i)
        test(volume()==det!=0,name,'Casoratian',i)
    f=[dot(row,start) for row in rows[:300]]
    flips=[j for j in range(1,len(f)) if f[j]*f[j-1]<0]
    zeros=[j for j,x in enumerate(f) if x==0]
    return flips,zeros

cert=json.loads((Path(sys.argv[1])/'cert/conj33_certificate.json').read_bytes())
test([w['id'] for w in cert['witnesses']]==list(inputs)==cert['manifest']['witnesses'],'inventory')
for rec in cert['witnesses']:
    name=rec['id']
    P,Q,j,target=inputs[name]
    p,q=P.jet(),Q.jet()
    P.compare(rec['P'],rec['plaurent'])
    m=no_natural_root(Q.compare(rec['Q'],rec['qlaurent']))
    test(admissible(p) and classify(p)[0]==j,name)
    o=order(p,q)
    regime,params,D=data(p,q,j,o)
    test(type(o) is type(rec['order']) and o==target==rec['order'] and rec['case']=='II-'+str(j) and rec['regime']==regime,name,o,regime)
    test(rec['verdict']==('fails' if o!=None else 'holds'),name)
    test(rec['s']==(str(root(1+3*p[1])) if j==1 else None),name)
    test({k:show(v) for k,v in params.items()}==rec['data'],name,params,rec['data'])
    print(name,'PASS',rec['case'],rec['verdict'],'order',o,'D',D,'Q tail from',m,rec['data'])
test(inputs['W12'][1](3)==-4 and inputs['W12'][1](4)==-5 and inputs['W12'][1](2)==-3,'N')
test(inputs['W11'][1](26)<0<inputs['W11'][1](27),'W11')
for n in range(4):
    test(9*inputs['W2'][0](n)+27*inputs['W2'][1](n)+2==0,'constant g W2')
    test(9*inputs['W3'][0](n)+27*inputs['W3'][1](n)+2==0,'constant g W3')
print('R12 PASS all inputs, full jets, domains, orders and data. W12 minimum N=4 for L=5, 2 for L=3.')
orbits=[('W4',[1]*3),('W8',[1]*3),('W10',[1]*3),('W5',[1,2,3])]
for i,((w,start),record) in enumerate(zip(orbits,cert['orbits'],strict=True),1):
    flips,zeros=orbit(w,*inputs[w][:2],start)
    test(record==dict(id='O'+str(i),witness=w,init=list(map(str,start)),nmax=300,
                      casoratian_checked=300,sign_changes=flips,zeros=zeros),i,flips,zeros)
    print('O'+str(i),'PASS',w,flips,'zeros',zeros,'Casoratian 300')

def row(s):
    return list(map(F,s.split()))
# Exact sign grid including all the listed self tests.
checks=[(-2,3,0),(-2,2,-1),(-2,4,1),(-1,0,-1),(0,0,0),(1,0,1),
        (F(-2,27),F(1,3),0),(F(-1,9),F(1,3),-1),(0,3,1)]
for C,S,sg in checks:
    d=F(S)/3
    test(surd(C,2*d,d)==sg,'V12 sign',C,S)
print('V12 PASS 9 scalar signs', [z for x,y,z in checks])
grid=[row(s) for s in ['-1 -1/2 -1/3 -1/4 0 1/2 1 5/4 3/2 2',
      '-4 -3 -5/2 -2 -3/2 -1 0 1/2 1','-1 -1/8 -1/9 -1/10 -1/18 0 1','-1 0 1']]
hits=Counter()
for lead0,p0,p1,p2,p3 in product(row('0 1 -1'),*grid):
    ok=not lead0 and (base<p0<1 or (p0==1 and p1<-2) or
        (p0==base and (p1>0 or (p1==0 and p2>=-F(1,9)))))
    pp=[lead0,p0,p1,p2,p3,F(0)]
    test(admissible(pp)==ok,'P equivalence',pp)
    hits[(int(lead0),classify(pp)[0] if ok else None)]+=1
print('P-grid PASS',sum(hits.values()),hits)
# Scan exact contacts, +/- one microscopic perturbation at EVERY order,
# with an opposing lower term. Include zero fast mode, vanishing trace,
# sharp upper endpoint, and arbitrarily small nonzero gaps on a rational grid.
tiny=F(1,10**25)
eps=row('-1 0 1')
contacts=Counter()
for s,p1,p2,p3 in product([F(0),tiny,F(1,4),F(1,2),F(1),2-tiny,F(2)],
                      [-2-tiny,*row('-3 -2 -1 -1/4 0 1'),tiny],
                      [*row('-2 -1/9 -2/27 0 2/9 1'),F(-1,9)+tiny],row('-1 0 1')):
    p0=(s*s-1)/3
    pp=[F(0),p0,p1,p2,p3,F(0)]
    if not admissible(pp):continue
    j,d,rp=classify(pp)
    if root(d)==None:continue
    q=[x+y*root(d) for x,y in rp]
    depth={1:3,2:2,3:4}[j]
    test(len(q)==depth+1,'precision')
    if j==1:
        a=(1+s)/3
        test(q==[0,a**3-a*a-p0*a,-p1*a,-p2*a-(a+p0+p1)**2/(4*s)],'II-1 root')
        if s==2:test(-p2-q[3]==(2+p1)**2/8>0,'I/II overlap')
    for i,sg in product(range(depth+2),[-1,0,1]):
        qq=q+[F(0)]*3
        qq[i]+=sg*tiny
        if sg:qq[i+1]-=sg*10**25
        o=order(pp,qq)
        test(o==(1-i if sg<0 and i<=depth else None),'contact',pp,i,sg)
        contacts[j,o]+=1
test(all((j,o) in contacts for j,d in [(1,3),(2,2),(3,4)] for o in range(1-d,2)),'missing failure cell')
print('Q-grid PASS',sum(contacts.values()),contacts)
# Extra genuine examples, including strict/equality seams with no poles or zeros.
def extra(label,P,Q,j,o):
    p,q=P.jet(),Q.jet()
    test(classify(p)[0]==j and order(p,q)==o,label,p,q)
    m=len(Q.c)-1
    # Multiply by (x+b)^m first, in y=x+b coordinates.
    num=list(reversed(Q.c))+[Q.slope]
    num[m]-=Q.b*Q.slope
    no_natural_root(trans(num,Q.b))
    if label=='sqrt-c=0':
        test(p[1]==1 and F(1,2)+p[2]/2-(q[2]+p[2])/4==0,'c')
    if label=='k+beta1=0':
        test(p[1]==F(-1,4) and 1+4*p[2]==0,'trace')
    print('extra PASS',label,'II-'+str(j),o)
extra('triple-C=0',b,R(omega,0,omega,omega),3,None)
extra('II-2-e=-2',R(base,1),R(omega,base,-1),2,None)
extra('II-1-q2+b=0',R('-5/16'),R('25/864',0,'-25/2304'),1,None)
extra('B=0',R(base),R(omega,0,-1,b=8),3,-2)
extra('q0=0',R(base),R(0,1),3,0)
extra('r0=0-sqrt',R('-1/4'),R(0,-1),1,-1)
extra('r0=0-Euler',R('-1/4'),R(0,0,-1),1,-2)
extra('k+beta1=0',R('-1/4','-1/4'),R(0,'1/8',-1,b=20),1,-2)
extra('sqrt-c=0',R(1,-3),R(-1,-1),1,-1)
extra('II-1-unbounded',R(0),R(-1,slope=-1),1,1)
extra('II-2-unbounded',R(base,1),R(-1,slope=-1),2,1)
extra('II-2-constant',R(base,1),R('1/54'),2,0)
extra('nonsquare-s',R('1/3'),R(-2),1,0)
extra('II-2-p2<-1/9',R(base,1,-1),R(omega,-1,b=30),2,-1)
extra('k=1-q2+b=0',R('-1/4'),R(0,0,'-1/32',b=1),1,None)
# Lemma P: exact discriminant and sign at the test point, including near-ties.
np=0
for i in range(201):
    s=F(i,100)
    a=(1+s)/3
    p0=(s*s-1)/3
    r0=a**3-a*a-p0*a
    for q0 in [r0-tiny,r0-F(1,37),r0-1,r0-10**15]+([F(0)] if r0>0 else []):
        disc=p0*p0+4*p0**3-4*q0-27*q0*q0-18*p0*q0
        test(disc<0 and -p0**3-q0>0 and (1-s)/3<=F(1,3),'P root',p0,q0)
        np+=1
print('Lemma P PASS',np,'strict comparisons')
# Check the cone using extremal admissible errors (including equality at its rim).
nc=0
for i,j,l in product(range(1,33),range(9),range(17)):
    d=F(i,32)
    eps=d*j/64
    ratio=F(l,16)
    upper=(1-d)*ratio+eps*(1+ratio)
    lower=1-eps*(1+ratio)
    test(upper<=1-3*d/4<1-d/4<=lower,'cone')
    test(upper/lower<=(1-d/2)*ratio+2*eps,'contraction')
    test((1-3*d/4)/(1-d/4)<=1-d/2,'kernel comparison')
    nc+=1
print('DPL PASS',nc,'normalized cone extremes')
# Enumerate initial values and time-varying coefficients. Early nonpositive
# terms reject an attempted counterexample immediately.
nchecks=0
for initial in product([1,2,3,9,31],repeat=3):
    for coefs in product(list(product([-9,0,1],[-3,-4,-9])),repeat=3):
        f=list(initial)
        for i,(p,q) in enumerate(coefs):
            f.append(f[-1]+p*f[-2]+q*f[-3])
            if f[-1]<=0:break
        test(min(f)<=0,'Qinf violation',initial,coefs)
        nchecks+=1
print('Lemma Qinf PASS',nchecks,'attempts at six positive terms')

# Construct two independent positive solutions *first*, then solve for P,Q.
# For y=x+m, R(y)=A+U/y+V/y^2 and similarly S. Clear denominators.
from itertools import combinations
def mul(*polys):
    acc=[F(1)]
    for poly in polys:
        z=[F(0)]*(len(acc)+len(poly)-1)
        for i,x in enumerate(acc):
            for j,y in enumerate(poly):z[i+j]+=x*y
        acc=z
    return acc
def diff(x,y):return [u-v for u,v in zip(x,y,strict=True)]
def tail_poly(g):
    return bool(g[0]) and all(v*g[0]>=0 for v in g)
def asjet(num,den):
    num,den=num.copy(),den.copy()
    while len(num)>1 and not num[-1]:num.pop()
    while not den[-1]:den.pop()
    test(len(num)<=len(den),'unbounded constructed')
    rem=[F(0)]*(len(den)-len(num))+num[::-1]+[F(0)]*5
    jet=[F(0)]
    for i in range(5):
        c=rem[i]/den[-1]
        jet.append(c)
        for j,v in enumerate(reversed(den)):rem[i+j]-=v*c
    return jet
Y=row('0 0 1')
T=mul(trans(Y,1),trans(Y,2))
def value(w):return mul(trans(w,1),diff(trans(w,2),trans(Y,2)))
fam=Counter()
for r,s in combinations(list(product(row('-1 0 1'),row('-1 0 1'),row('1/4 1/3 1/2 2/3 1'))),2):
    r,s=list(r),list(s)
    d=mul(diff(r,s),T)
    pr=diff(mul(r,value(r)),mul(s,value(s)))
    qr=mul(r,s,diff(value(s),value(r)))
    if not any(qr):
        fam['Q=0']+=1
        continue
    for m in [10,100,1000,10000]:
        if all(tail_poly(trans(z,m)) for z in [r,s,d,qr]):break
    else:raise ArithmeticError('tail')
    pp=asjet(trans(pr,m),trans(d,m))
    qq=asjet(trans(qr,m),trans(mul(d,Y),m))
    for n in [0,1,4]:
        y=m+n
        for w in (r,s):
            test(ev(w,y)*ev(value(w),y)*ev(d,y)==ev(T,y)*
                 (ev(w,y)*ev(pr,y)+ev(qr,y)),r,s,n,'constructed recurrence')
    if not admissible(pp):
        fam['outside']+=1
        continue
    j=classify(pp)[0]
    fam[j]+=1
    test(order(pp,qq)==None,'THEOREM A COUNTEREXAMPLE',r,s,m,pp,qq)
print('Theorem A positive-pair search PASS',sum(fam.values()),fam)
extra('D=0-b=0',R(0,0,'-1/6'),R('-4/27'),1,None)
pp=R(0,0,'-1/6').jet()
test([x+y for x,y in classify(pp)[2]]==[0,-F(4,27),0,0],'generic support only')
# II-2 positive pair test. B=1/(x+8)+j/(x+8)^2, A=0.
# For j=7,8,9, g=1 and the solution with d=Delta g initially 1,1
# are independent and positive: Delta^2 d = B*d, so d stays positive and increasing.
for j in (7,8,9):
    P=R(base,F(1,9),F(j,9),b=8)
    Q=R(omega,-omega,-j*omega,b=8)
    extra('II-2 positive pair j='+str(j),P,Q,2,None)
    test(0<1-27*Q(0)<1 and Q.jet()[3]==(8-j)*omega,'II-2 cutoff')
    test(all(9*P(n)+27*Q(n)+2==0 for n in range(3)),'A=0')
