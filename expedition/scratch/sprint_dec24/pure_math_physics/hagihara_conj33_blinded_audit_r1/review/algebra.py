"""Independent identity checks. Only the certificate DATA are read, as comparison targets.
Run python3 -I -B algebra.py /path/to/snapshot. Coefficients live in Q.
A monomial is a sorted tuple of (indeterminate name, signed exponent). No rounding.
"""
from fractions import Fraction as Q
from itertools import permutations
from math import comb, prod
from pathlib import Path
import json, sys

cert=json.loads((Path(sys.argv[1])/'cert/conj33_certificate.json').read_bytes())
count=0
def check(ok,tag):
    global count
    if not ok:
        raise ArithmeticError('FAIL '+str(tag))
    count+=1

class Ring:
    def __init__(self,terms):
        self.d={m:c for m,c in terms.items() if c}
    def __neg__(u): return Ring({m:-c for m,c in u.d.items()})
    def __add__(u,v):
        d=u.d.copy()
        for m,c in elt(v).d.items(): d[m]=d.get(m,0)+c
        return Ring(d)
    __radd__=__add__
    def __sub__(u,v): return u+(-v)
    def __rsub__(u,v): return -u+v
    def __mul__(u,v):
        d={}
        for a,x in u.d.items():
            for b,y in elt(v).d.items():
                t=dict(a)
                for j,e in b: t[j]=t.get(j,0)+e
                m=tuple(sorted((j,e) for j,e in t.items() if e))
                d[m]=d.get(m,0)+x*y
        return Ring(d)
    __rmul__=__mul__
    def __pow__(u,j):
        if j<0:
            ((m,c),)=u.d.items()
            return Ring({tuple((i,b*j) for i,b in m):Q(c)**j})
        if not j: return elt(1)
        if j==1: return u
        h=u**(j//2)
        return h*h*u if j%2 else h*h
    def __truediv__(u,v): return u*elt(v)**(-1)
    def __rtruediv__(u,v): return v*u**(-1)
    def sub(u,**kw):
        return elt(sum(c*prod(elt(kw.get(i,X(i)))**j for i,j in m) for m,c in u.d.items()))
    def cut(u,bound):
        return Ring({m:c for m,c in u.d.items() if dict(m).get('e',0)<bound})
    def coeff(u,i,name='e'):
        return Ring({tuple((k,b) for k,b in m if k!=name):c for m,c in u.d.items()
                     if dict(m).get(name,0)==i})
    def val(u):
        return min((dict(m).get('e',0) for m in u.d), default=999)
def elt(v):
    if isinstance(v,Ring):return v
    checktype=type(v)
    if checktype not in (int,Q): raise TypeError(v)
    return Ring({():Q(v)})
def X(v):return Ring({((v,1),):Q(1)})
def vars_(names):return map(X,names.split())
def eq(a,b,name):
    if isinstance(a,(list,tuple)):
        check(len(a)==len(b),name)
        for i,(u,v) in enumerate(zip(a,b)):eq(u,v,(name,i))
    else:
        residual=elt(a)-b
        check(not residual.d,(name,list(residual.d.items())[:4]))
def dot(a,b):return sum(u*v for u,v in zip(a,b,strict=True))
def mv(A,v):return [dot(r,v) for r in A]
def mm(A,B):return [[dot(r,c) for c in zip(*B)] for r in A]
def det(A):
    return sum((-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))*
               prod(A[i][j] for i,j in enumerate(p)) for p in permutations(range(len(A))))
def pencil(A,y):
    return [[(y if i==j else 0)-x for j,x in enumerate(r)] for i,r in enumerate(A)]
def Id(n):return [[int(i==j) for i in range(n)] for j in range(n)]
def matcut(A,b):return [[elt(u).cut(b) for u in r] for r in A]
def eigen(A,y,v,f):
    eq(det(pencil(A,y)),f,'characteristic')
    eq(mv(pencil(A,y),v),[0]*(len(v)-1)+[f],'eigenvector')
def disc3(c2,c1,c0):
    # minus the resultant of the monic cubic with its derivative
    lhs=[1,c2,c1,c0]
    rhs=[3,2*c2,c1]
    return -det([lhs+[0],[0]+lhs]+[[0]*j+rhs+[0]*(2-j) for j in range(3)])
def decoded(terms):return sum(Q(x)*prod(X(i)**b for i,b in m) for x,m in terms)
def series(terms):return sum(decoded(z)*e**j for j,z in terms)
def shift(U,j=1,depth=5):
    # z=1/n -> z/(1+j*z). Truncation is modulo z**(depth+1).
    return sum(elt(v)*comb(l+i-1,i)*(-j)**i*e**(l+i)
               for l,v in enumerate(U) if l for i in range(depth+1-l))+elt(U[0])
def binom(q,t,n):
    y=term=elt(1)
    for j in range(1,n+1):
        term=term*t*(q-j+1)/j
        y+=term
    return y

P,T,x,y,z,a,e=vars_('P Q x y z a e')
F=[x,y,z,z+P*y+T*x]
def dif(fs):
    return [fs[i+1]-fs[i] for i in range(len(fs)-1)]
def delta(fs,i):
    for _ in range(i):fs=dif(fs)
    return fs[0]
def rescaled(r):return [u*r**(-i) for i,u in enumerate(F)]
g=rescaled(Q(1,3))
eq(delta(g,3),(9*P+3)*delta(g,1)+(9*P+27*T+2)*x,'triple form')
eq((z-Q(1,3))**3,z**3-z**2+z/3-Q(1,27),'triple factor')
print('R1 PASS')
p=3*a*a-2*a
s=3*a-1
r=a**3-a*a-p*a
k=s/a
eq([p,a,k,r,r+p**3],[(s*s-1)/3,(s+1)/3,3-1/a,-(1+s)**2*(2*s-1)/27,
                        (1+s)**2*s**3*(s-2)/27],'critical parameter')
eq(z**3-z*z-p*z-r,(z-a)**2*(z-(1-2*s)/3),'factor')
eq(a*(1-k),(1-2*s)/3,'fast mode')
eq(3*z*z-2*z-p,3*(z-a)*(z-(1-s)/3),'critical points')
eq(disc3(-1,-p,-T),-27*(T-r)*(T-r.sub(a=Q(2,3)-a)),'extrema/discriminant')
g=rescaled(a)
eq(delta(g,3)+k*delta(g,2),(P-p)/a**2*delta(g,1)+((P-p)*a+T-r)/a**3*x,'double form')
p1,p2,p3,q1,q2,q3,d,b=vars_('p1 p2 p3 q1 q2 q3 D b')
eq((p1*e+p2*e**2+p3*e**3)*a+d-p1*a*e-b*e**2,d+(p2*a-b)*e**2+p3*a*e**3,'II-1 D')
eq(a+p+p1,s*a+p1,'slope')
eq((1-2*e+e**2),(1-e)**2,'upper bound')
print('R2 PASS including factorization, cubic discriminant and D')
K,A,B=vars_('k A B')
# Direct forward difference coordinates (g, dg, d2g). No assumed G.
change=[[1,1/K,0],[0,1,1/K],[0,0,1]]
inv=[[1,-1/K,1/K**2],[0,1,-1/K],[0,0,1]]
eq(mm(change,inv),Id(3),'R3 inverse')
raw=[[1,1,0],[0,1,1],[A,B,1-K]]
G=mm(mm(change,raw),inv)
L=dot([A,B,0],mv(inv,[x,y,z]))
eq(mv(G,[x,y,z]),[x+y,y+L/K,(1-K)*z+L],'R3 evolution')
eq(G,[[1,1,0],[A/K,1+(B-A/K)/K,(-B/K+A/K**2)/K],
     [A,B-A/K,1-K-B/K+A/K**2]],'R8 G')
print('R3 PASS including derivation of G')
n,t,u,v,H,S=vars_('n t u v H S')
def scaled(h,hp):
    return [[1,h,0],[0,h/hp,h*h/hp],[A/hp**2,B*h/hp**2,h*h/hp**2]]
def transfer(h,q):
    eq(mv(scaled(h,q),[x,y/h,z/h**2]),[x+y,(y+z)/q,(z+B*y+A*x)/q**2],'scaled dynamics')
transfer(1/n,X('q'))
Eu=[[1,1/n,0],[0,1+1/n,(n+1)/n**2],[(n+1)**2*A,(n+1)**2*B/n,(1+1/n)**2]]
eq(mv(Eu,[x,n*y,n*n*z]),[x+y,(n+1)*(y+z),(n+1)**2*(z+B*y+A*x)],'Euler exact')
al=9*p3+27*q3
C=9*p2+al
s3=1+9*p2
M=[[0,1,0],[0,1,1],[al,9*p2,2]]
tr=[[elt(w).sub(n=1/e,A=al*e**3+u*e**4,B=9*p2*e**2+v*e**3) for w in row] for row in Eu]
eq(matcut(tr,2),[[int(i==j)+e*w for j,w in enumerate(row)] for i,row in enumerate(M)],'Euler leading')
phi=z*(z-1)*(z-2)-9*p2*z-al
eigen(M,z,[1,z,z*(z-1)],phi)
eq(phi.sub(z=1+x),x**3-s3*x-C,'depress')
eq(disc3(-3,2-9*p2,-al),4*s3**3-27*C*C,'indicial discriminant')
c=(p2+p3)/3+2*t**3/27
eq((2*t**3/27)**2,Q(4,81**2*3)*(3*t**2)**3,'c radical squared, both nonnegative')
eq(27*(q3+c),C+2*t**3,'Hagihara c')
eq([x**3-3*t*t*x+2*t**3,x**3-3*t*t*x-2*t**3,3*x*x-3*t*t],
   [(x-t)**2*(x+2*t),(x+t)**2*(x-2*t),3*(x-t)*(x+t)],'both boundaries and derivative')
eq(27*(C+2*t**3)*(C-2*t**3),27*C*C-4*(3*t*t)**3,'radical test')
eq(9*(-Q(1,3)+p2*e**2+p3*e**3)+27*(Q(1,27)-p2*e**2/3+q3*e**3)+2,al*e**3,'alpha3')
eq(9*(-Q(1,3)+p2*e**2+p3*e**3)+27*(Q(1,27)-p2*e**2/3-c*e**3+d)+2,27*d+(9*p3-27*c)*e**3,'II-3 D')
eq(9*(-Q(1,3)+p1*e)+27*(Q(1,27)-p1*e/3+d)+2,27*d,'II-2 D')
eq((1-x/2)-(1+x),-3*x/2,'real parts')
print('R4 PASS including both cubic endpoints, resultant, II-2/3 cancellations')
transfer(H,H/S)
M0=[[0,1,0],[0,0,1],[-1,0,0]]
Err=[[0,0,0],[0,(S-1)/H,S-1],[S*S*A/H**3+1,S*S*B/H**2,(S*S-1)/H]]
eq(scaled(H,H/S),[[int(i==j)+H*(M0[i][j]+Err[i][j]) for j in range(3)] for i in range(3)],'cube error')
eigen(M0,z,[1,z,z*z],z**3+1)
eq((z+1)*((z-Q(1,2))**2+Q(3,4)),z**3+1,'cube roots')
mod=(1+H/2)**2+Q(3,4)*H*H
eq([mod,mod-(1-H)**2,mod-(1+H/2)**2,(1+H)**2-mod],[1+H+H*H,3*H,3*H*H/4,H],'cube norm')
for be,ae,power in [(-1,-1,-1),(-2,-1,-4),(-2,-2,-2)]:
    check(3*be-2*ae==power and -3-ae<0 and -3<ae<0,'cube exponents')
print('R5 PASS including all three cube regimes')
bet=p1/a**2
alpha=(a*p2+q2)/a**3
eq(k+bet,(a+p+p1)/a**2,'linear')
eq(a**4*((k+bet)**2+4*k*alpha),4*s*(q2+p2*a)+(a+p+p1)**2,'discriminant cleared')
Ms=[[0,1],[A/K,1+B/K]]
eigen(Ms,z,[1,z],z*z-(1+B/K)*z-A/K)
eq(K**2*((1+B/K)**2+4*A/K),(K+B)**2+4*K*A,'normalized')
print('R6 PASS')
comp=[[0,1,0],[0,0,1],[T,P,1]]
eigen(comp,z,[1,z,z*z],z**3-z*z-P*z-T)
eq(det(comp),T,'Casoratian')
eq(det([[1,1,1],[x,y,z],[x*x,y*y,z*z]]),(y-x)*(z-x)*(z-y),'basis')
eq((u*u+v*v-z*z)-(-P-z),P+2*u*z+u*u+v*v-z*(2*u+z-1),'Vieta reduction')
eq((-P)**3-(-P)**2-P*(-P)-T,-P**3-T,'chi')
print('R7 PASS including companion, Vandermonde and Casoratian')
# Build N with *independent* primed variables first, then substitute shifted jets.
Ap,Bp,eta,a1,a2,b1=vars_('Ap Bp eta a1 a2 b1')
def refinement(U,V):
    return [[1,0,0],[0,1,V/K**3-U/K**4],[U/K,0,1]]
R=refinement(A,B)
mu=-B/K**3+A/K**4
nu=A/K
mup=-Bp/K**3+Ap/K**4
nup=Ap/K
Ri=[[1,0,0],[-mup*nup,1,mup],[-nup,0,1]]
eq(det(R),1,'det R')
eq(mm(Ri,refinement(Ap,Bp)),Id(3),'shifted inverse')
eq(mm(inv,R)[0],[1+nu/K**2,-1/K,mu/K+1/K**2],'observable')
N=mm(mm(Ri,G),R)
eq(N[0],[1,1,-mu],'exact first row')
def localized(j,aroot=None):
    aa=[0,(a1 if j==2 else 0) if aroot is None else aroot,a2,X('a3')]
    bb=[0,b1,X('b2'),X('b3')]
    val={label:shift(seq,step,3).sub(e=e**j) for label,seq,step in
         [('A',aa,0),('B',bb,0),('Ap',aa,1),('Bp',bb,1)]}
    return [[elt(q).sub(**val).cut(4*j) for q in row] for row in N]
E=localized(1)
U=localized(2)
forms={'euler':E,'sqrt':U}
for Mj,lead,bounds in [
    (E,[[1,1,b1*e/K**3],[a2*e**2/K,1+b1*e/K,0],[0,b1*e,1-K-b1*e/K]],
     [[None,None,2],[3,2,2],[3,2,2]]),
    (U,[[1,1,0],[a1*e**2/K,1+(b1/K-a1/K**2)*e**2,0],[0,0,1-K+(a1/K**2-b1/K)*e**2]],
     [[None,None,2],[4,4,4],[4,2,4]])]:
    for i,j in ((i,j) for i in range(3) for j in range(3)):
        residue=Mj[i][j]-lead[i][j]
        if bounds[i][j] is None:eq(residue,0,'exact')
        else:check(residue.val()==bounds[i][j],('generic first omitted power',i,j))
labels=set()
for item in cert['series_claims']:
    i,j=item['entry']
    family=item['regime']
    check(item['id']==family+'_N'+str(i)+str(j),'series label')
    labels.add((family,i,j))
    eq(forms[family][i][j].cut(item['upto']),series(item['coeffs']),item['id'])
check(len(labels)==len(cert['series_claims'])==18,'series coverage')
slow=[[E[0][0],E[0][1]*e],[(1+e)*E[1][0]/e,(1+e)*E[1][1]]]
eq(matcut(slow,2),[[1,e],[a2*e/K,1+(1+b1/K)*e]],'Euler slow')
# Use e = n^(-1/2) here so integer exponents describe every coupling.
ec=[E[0][2].sub(e=e**2)*e,(1+e**2)*E[1][2].sub(e=e**2)/e,
    E[2][0].sub(e=e**2)/e,E[2][1].sub(e=e**2)*e]
check([f.val() for f in ec]==[3,3,5,3],'Euler cross')
print('R8 PASS all 18 entries, exact inverse and observable, scaled Euler cross powers /2 = 3 3 5 3')
Ueta=[[w.sub(a1=-K*eta**2) for w in row] for row in U]
scale=binom(Q(1,2),e*e,3)
h=eta*e
Smat=[[Ueta[0][0],Ueta[0][1]*h],[Ueta[1][0]*scale/h,Ueta[1][1]*scale]]
c=Q(1,2)+b1/K+eta**2/K
eq(matcut(Smat,3),[[1,h],[-h,1+c*e**2]],'sqrt slow')
coef=-c*e/(4*eta)
cp=coef*binom(-Q(1,2),e*e,2)
eq((cp*scale).cut(6),coef,'shift')
left=[[1,cp],[cp,1]]
right=[[1,-coef],[-coef,1]]
den=1-coef**2
eq(mm([[1,coef],[coef,1]],right),[[den,0],[0,den]],'K adjugate')
numer=mm(mm(left,matcut(Smat,4)),right)
Z=matcut([[w*(1+coef**2) for w in row] for row in numer],3)
eq(Z,[[1+c*e**2/2,h],[-h,1+c*e**2/2]],'R9 full')
eq(c,decoded(cert['k_transform']['c']),'cert c')
eq(Z,[[series(w) for w in r] for r in cert['k_transform']['Z']],'cert Z')
# complex check via ordered pairs, i^2=-1
for sign in [-1,1]:
    rot=[[x,y],[-y,x]]
    # (1, sign*i) split into real and imaginary parts.
    eq([mv(rot,[1,0]),mv(rot,[0,sign])],[[x,-sign*sign*y],[sign*y,sign*x]],'rotation eigenpair')
eq(det(pencil([[x,y],[-y,x]],z)),(z-x)**2+y*y,'rotation')
# Substitute e -> e^2, where new e=n^(-1/4), suppress units tending to 1.
sc=[Ueta[0][2].sub(e=e**2)*e,Ueta[1][2].sub(e=e**2)/(eta*e),
    Ueta[2][0].sub(e=e**2)/e,Ueta[2][1].sub(e=e**2)*eta*e]
check([f.val() for f in sc]==[5,7,7,5],'sqrt cross')
print('R9 PASS averaged matrix and sqrt cross powers /4 = 5 7 7 5')
# At k=2 fast diagonals tend to -1. Extract coefficients from their negatives.
es=(slow[0][0]+slow[1][1]).sub(k=2).coeff(1)/2
ef=(-E[2][2].sub(k=2)*binom(Q(1,2),e,2)).coeff(1)
ss=((Z[0][0]**2+Z[0][1]**2).sub(k=2)).coeff(2)/2
sf=(-Ueta[2][2].sub(k=2)*binom(Q(1,4),e*e,2)).coeff(2)
kap=2*eta**2
eq([es,ef,es-ef,ss,sf,ss-sf],[(2+b1)/4,(b1+1)/2,-b1/4,
    Q(1,4)+b1/4+3*kap/8,Q(1,4)+b1/2+kap/4,-b1/4+kap/8],'gaps')
for field,value in zip(('euler_slow','euler_fast','euler_gap','sqrt_slow','sqrt_fast','sqrt_gap'),
                       (es,ef,es-ef,ss,sf,ss-sf),strict=True):
    eq(value,decoded(cert['gaps'][field]),field)
eq((1+x*e)**2+(y*e)**2-(1+z*e)**2,2*(x-z)*e+(x*x+y*y-z*z)*e**2,'Euler moduli')
print('R10 PASS all six exponents/gaps from transformed blocks')
L=X('L')
f=[x,y,z]
for i in range(3):f.append(f[i+2]+f[i+1]-L*f[i])
eq(f[5],-(L-3)*z-(L-2)*y-2*L*x,'Qinf')
eq(f[5].sub(L=3),-y-6*x,'endpoint')
# Exact residual propagation valid for arbitrary nonnegative slacks.
g=[x,y,z]
for i,h0 in enumerate((u,v,t)):g.append(g[i+2]+g[i+1]-L*g[i]-h0)
eq(f[5]-g[5],2*u+v+t,'slacks')
print('R11 PASS including sign-preserving slack propagation')
# DPL: normalize |lambda|=1, d=delta/|lambda|, b=error/|lambda|.
eq((1-d/2)*(1-2*b)-(1-d+b),d/2-3*b+d*b,'DPL ratio')
eq((1-d/2)*(1-d/4)-(1-3*d/4),d*d/8,'DPL product')
eq(d/2-3*b+d*b,d/8+3*(d/8-b)+d*b,'positive slack')
eq(2*b,4*(b/d)*(d/2),'DPL forcing')
eq(1-d/4-(1-d),3*d/4,'cone')
print('DPL PASS algebraic slack identities')
# Ancillary prose challenges. Scalar r rescaling does not change these powers.
# Raw slow-to-fast row (A,(B-A/k)/scale); reverse column (0,scale_next*zeta).
# Euler W7: b1=0, B=0 identically. Square-root W8: eta^2=3/4,k=3/2,b1=9/4.
def raw_orders(aa,bb,kk,sc):
    return [min(aa.val(),(bb/sc-aa/(kk*sc)).val()),((-bb/kk**2+aa/kk**3)*sc).val()]
check(raw_orders(-Q(27,125)*e**2,elt(0),Q(3,5),1/e)==[2,1],'W7')
check(raw_orders(-Q(9,8)*e**2,Q(9,4)*e**2,Q(3,2),1/e)==[2,1],'W8 raw')
w8=[[w.sub(k=Q(3,2),a1=-Q(9,8),b1=Q(9,4)) for w in row] for row in U]
check([w8[0][2].val(),w8[2][1].val()+1]==[2,3],'W8 refined')
print('H415-418 FAIL raw product W7 n^-3, W8 n^-3/2. W8 refined n^-5/2')
eq(phi.sub(p2=-Q(1,9),p3=Q(2,9),q3=-Q(1,27)),(z-1)**3,'t=0')
print('H345-346,369 FAIL as unrestricted root descriptions: two discriminant endpoints for t>0, triple at t=C=0')

eq(phi.sub(p2=-Q(1,18),p3=Q(1,9),q3=-Q(1,27)),z*((z-Q(3,2))**2+Q(1,4)),'W3 roots')
eq(phi.sub(p2=-Q(1,9),p3=Q(2,9),q3=-Q(2,27)),(z-1)**3+1,'W2 roots')
eq(phi.sub(p2=Q(2,9),p3=-Q(4,3),q3=Q(8,27)),(z+1)*(z-2)**2,'W14 roots')
eq((x-(1-2*u))*((x-u)**2+v*v),
   x**3-x*x+(2*u*(1-2*u)+u*u+v*v)*x-(1-2*u)*(u*u+v*v),'Vieta factorization')
# Additional cross-check on the external sufficiency dependency (v2, pp.10-14).
s0,s1,s2,ell,ell1,k3,p4=vars_('s0 s1 s2 ell ell1 k3 p4')
pt=1-s2
qt=pt*s1+P
rt=qt*s0+T
d0=y-s0*x
d1=z-s1*y
d2=F[3]-s2*z
eq(d2,pt*d1+qt*d0+rt*x,'Hagihara (10)')
eq(d2-ell1*d1,(pt-ell1)*(d1-ell*d0)+(ell*(pt-ell1)+qt)*d0+rt*x,'Hagihara (12)')
q=[Q(1,2),Q(1,4),-2*k3+Q(1,4)]
eq((shift(q,0)*(1-shift(q))).cut(4),Q(1,4)+e**2/16+(Q(1,16)-k3)*e**3,'barrier (16)')
def coeffs(a0,x1,x2,p0,first,second):
    v0,v1,v2=[shift([a0,x1,x2],i,4) for i in range(3)]
    qt=((1-v2)*v1+p0+first*e+second*e**2+p3*e**3+p4*e**4).cut(5)
    return (qt*v0).cut(5),qt,((1-v2)*(1-v1)).cut(4)
# t is the optimum s1. Set p1 = 2*s*t - a - p0 to avoid divisions by s.
first1=2*s*t-a-p
rp,qt,denom=coeffs(a,t,s2,p,first1,p2)
eq(rp.cut(3),-r+first1*a*e+(p2*a+s*t*t)*e**2,'II-1 b')
eq(rp.coeff(3).coeff(1,'s2'),a*s,'II-1 slack')
eq((rp.coeff(3)-rp.coeff(3).sub(s2=0)),s2*a*s,'linearity')
eq(4*qt.coeff(0)+denom.coeff(0),s*s,'II-1 second-order threshold')
eq(qt.coeff(0).sub(a=1),1,'II-1 endpoint')
eq(first1.sub(a=1),4*t-2,'I/II overlap')
rp,qt,denom=coeffs(Q(1,3),s1,0,-Q(1,3),p1,p2)
eq(rp.cut(3),-Q(1,27)+p1*e/3+(p2/3+p1*s1)*e**2,'II-2 slack')
eq((qt-denom*(-Q(1,4)+9*p1*e/4)).cut(2),0,'II-2 kappa')
ptwo=(3*t*t-1)/9
rp,qt,denom=coeffs(Q(1,3),(1-2*t)/3,s2,-Q(1,3),0,ptwo)
eq(rp.cut(4),-Q(1,27)+ptwo*e**2/3+((ptwo+p3)/3+2*t**3/27)*e**3,'II-3 c')
eq((qt-denom*(-Q(1,4)-e**2/16)).cut(3),0,'II-3 kappa')
eq(rp.coeff(4)-rp.coeff(4).sub(s2=0),-s2*(t+Q(1,3))**2,'II-3 slack')
print('Hagihara v2 (10)-(12), (16), and three sufficiency expansions PASS')
eq(w8[0][2].coeff(2),Q(8,9),'W8 N02')
eq(w8[2][1].coeff(2),Q(15,4),'W8 N21')
eq(disc3(-3,1,-3),-400,'W1c upper side')
print('All expected algebra and counterexample checks PASS',count)
