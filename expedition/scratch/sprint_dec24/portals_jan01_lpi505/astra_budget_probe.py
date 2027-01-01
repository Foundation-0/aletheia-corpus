"""Run python3 astra_budget_probe.py > astra_budget_probe.json.

Inputs from Rudd are pinned in astra_spectral_inputs.json. The prime
enclosures, minorant theorem and arithmetic geometry are imported. Here we
check the polynomial signs, endpoint arithmetic and new budget independently.
"""
from fractions import Fraction as Q
from math import factorial, comb, lcm
from pathlib import Path
from hashlib import sha1
import json

assert __debug__
inputs = json.loads(Path(__file__).with_name('astra_spectral_inputs.json').read_text())
def data(name, directory='new69'):
    r=inputs['values'][directory+'/'+name]
    b=r['content'].encode()
    assert sha1(b'blob %d\0'%len(b)+b).hexdigest()==r['sha']
    return b.decode()


def floor(x):
    return x.numerator//x.denominator


scale=10**24
class I:
    """Intervals rounded outwards on a decimal grid with integer arithmetic."""
    def __init__(self, a,b=None):
        if isinstance(a,I):
            self.lo,self.hi=a.lo,a.hi
            return
        if b is None: b=a
        assert Q(a)<=Q(b)
        self.lo=Q(floor(Q(a)*scale),scale)
        self.hi=-Q(floor(-Q(b)*scale),scale)
    def __neg__(self): return I(-self.hi,-self.lo)
    def __add__(self,x): return I(self.lo+I(x).lo,self.hi+I(x).hi)
    __radd__=__add__
    def __sub__(self,x): return self+-I(x)
    def __rsub__(self,x): return I(x)+(-self)
    def __mul__(self,x):
        v=I(x)
        z=[a*b for a in (self.lo,self.hi) for b in (v.lo,v.hi)]
        return I(min(z),max(z))
    __rmul__=__mul__
    def __truediv__(self,x):
        v=I(x)
        assert v.lo*v.hi>0
        return self*I(1/v.hi,1/v.lo)
    def __rtruediv__(self,x): return I(x)/self
    def __pow__(self,n):
        y=I(1)
        for _ in range(n): y=y*self
        return y
    def out(self):
        return [floor(10**6*self.lo),-floor(-10**6*self.hi)]


def series(u,sign,n=32):
    # 0 <= u <= 1/3, series for atan or atanh.
    assert 0<=u<=Q(1,3)
    s=sum(sign**i*u**(2*i+1)/(2*i+1) for i in range(n))
    e=u**(2*n+1)/((2*n+1)*(1-u*u))
    return I(s-e,s+e)


pi=16*series(Q(1,5),-1)-4*series(Q(1,239),-1)
L=2*series(Q(1,3),1)
def ln(x):
    if isinstance(x,I): return I(ln(x.lo).lo,ln(x.hi).hi)
    x=Q(x)
    assert x>0
    j=x.numerator.bit_length()-x.denominator.bit_length()
    x*=Q(2)**(-j)
    if x<1: x*=2; j-=1
    assert 1<=x<2
    return j*L+2*series((x-1)/(x+1),1)


# H_N-log N-1/(2N) < Euler < previous + 1/(12N^2).
N=20000
def partial_zeta(k):
    z=sum(scale//(i**k) for i in range(1,N+1))
    return I(Q(z,scale),Q(z+N,scale))
euler=partial_zeta(1)-ln(N)-Q(1,2*N)+I(0,Q(1,12*N*N))
zeta3=partial_zeta(3)+I(0,Q(1,2*N*N))
def dilog_inv2(i):
    n=70
    return sum((I(Q(1,j*j*2**(i*j))) for j in range(1,n+1)),I(0))+I(0,Q(1,2**(i*n)))


def bernstein_test(p):
    """Sign test on [0,infinity) in exact integer arithmetic."""
    while p[-1]==0: p.pop()
    n=len(p)-1
    u=[a/comb(n,j) for j,a in enumerate(p)]
    den=lcm(*(a.denominator for a in u))
    stack=[([int(den*a) for a in u],0)]
    leaves=0
    while stack:
        a,dep=stack.pop()
        if min(a)>=0:
            leaves+=1
            continue
        assert dep<100 and min(a[0],a[-1])>=0
        b,c=[],[]
        while a:
            b.append(a[0]<<(len(a)-1))
            c.append(a[-1]<<(len(a)-1))
            a=[x+y for x,y in zip(a,a[1:])]
        stack.extend([(b,dep+1),(c[::-1],dep+1)])
    return leaves


def hexfraction(s):
    a,b=s.split('p')
    return Q(int(a.replace('.',''),16))*Q(2)**(int(b)-4*len(a.split('.')[1]))


def regulator_factor(d,q):
    c=[hexfraction(s) for s in data(f'relative_ce{d}.hex').split()]
    f=[Q(0)]*(len(c)+1)
    for j,v in enumerate(c):
        f[j]+=(q-d-2*j)*v
        f[j+1]+=(j+d)*v
        if j: f[j-1]+=j*v
    def poly(a,dual):
        return [sum(v*(-1)**(i+dual*j)*comb(d+j-1,j-i)/
                    (factorial(i)*comb(d+j-1,j))
                    for j,v in enumerate(a) if j>=i) for i in range(len(a))]
    g,h,t=poly(c,0),poly(c,1),poly(f,1)
    assert g[0]>0 and t[0]>0
    leaves=[bernstein_test(p) for p in (g,h,t)]
    return t[0]/(q*g[0]),leaves


def cosines():
    # 8x^3+4x^2-4x-1 has the three distinct ordered cosine roots.
    def f(x): return 8*x**3+4*x**2-4*x-1
    t=[I(1)]
    for j in [623489,-222521,-900969]:
        a,b=Q(j,10**6),Q(j+1,10**6)
        assert f(a)*f(b)<0
        for _ in range(36):
            x=(a+b)/2
            if f(x)*f(a)<0: b=x
            else: a=x
        t.append(I(a,b))
    return t


def main():
    C=120*L+58*ln(319)
    G=3*C/2-90*(ln(2*pi)+euler)
    chi=json.loads(data('relative_character.jsonl','bounds29/powers').splitlines()[-1])
    assert chi['limit']==12*2**30
    J=ln(chi['limit'])
    w=cosines()
    order=[]
    for a in [1,2,3]:
        # Widen either direction by one unit in the sixth decimal place.
        T=sum(I(x-1,x+1)*w[min(a*i%7,-a*i%7)]/10**6 for i,x in enumerate(chi['buckets']))
        order.append((2*G/3+10*pi**2/J-2*T)/J)
    assert order[1].hi<12
    beta=list(map(int,data('minor33.txt').split()))
    tri=json.loads(data('relative_triangles.json'))
    assert len(beta)==len(tri)==33
    savings=[]
    for i,(b,t) in enumerate(zip(beta,tri),1):
        coeff=(Q(b,10**10)-Q(1,110000))*i*i/338
        J=i*L
        mass=(2*G+180*(pi*pi/6-dilog_inv2(i))/J-2*I(t,t+1)/10**6)/J
        savings.append((coeff,mass))
    R=26*L
    base=G/13+90*(pi*pi*L/(3*R**2)-Q(7,2)*zeta3/R**3+2*pi**4/(15*R**4))
    base+=Q(json.loads(data('relative_smooth.json'))['upper'],10**6)
    l,u=ln(150800),ln(150900)
    omega=ln(2*pi)-(u+Q(24*149000,148999**2)+8*L+3*ln(11))/12
    period=30*omega+14*ln(l/pi)-(20*L+28*ln(11)+29*ln(29))/2+20*L
    M=ln(11)/4+45*L/192+ln(29)/900-I('.38')**2/(4*l)
    D=(ln(11)/4+L+ln(29)/30+u/12-ln('.38')+Q(1,4)+Q(2,148999))/M
    assert M.hi<Q('.763') and D.lo>Q('4.73')
    # Revised real-place inequality. 707/500 < sqrt(2).
    r=I('.03')
    M1=ln(11)/12+45*L/192+ln(29)/900-Q(14,15)*3*I('.15')**2/(4*l)
    M1+=(pi*pi/12-pi*r/(2*Q(707,500)))/(5*u)
    D1=(ln(11)/12+L+ln(29)/30+Q(1,3)+Q(1,1000)
        -ln('.15')+Q(1,4)+ln(5)/15)/M1
    assert M1.lo>Q('.377') and D1.hi<Q('9.6') and (l/pi).lo>Q('3.78')
    shift=42*ln(3)+6*ln('3.78')+Q('.60')
    old=json.loads(data('relative_two_tests.json','bounds29/powers'))
    table=[]
    for m in range(0,11,2):
        d,q=3*m,4*m+12
        B=base+d*(ln(R)-Q('.48359'))-sum(a*(x-d) for a,x in savings)+Q('.60')
        leaves=[]
        if not d: vol=I(0)
        elif d<18: vol=d*ln(210*pi*M)-ln(factorial(d+1))-ln(D)
        else:
            factor,leaves=regulator_factor(d,q)
            vol=d*ln(840*pi*M/q)+ln(factor)-ln(D)
        raw=2+m+(B-3*period+m*ln(7)/2-vol)/ln(29)
        assert raw.out()[1]<=old[m]<=68229379, (m,raw.out(),old[m])
        ratio=(ln(Q(473,960))+d*ln(Q(377,763))) if d else I(0)
        new=raw-(shift+ratio)/ln(29)
        table.append(dict(m=m,old_ceiling_millionths=old[m],new_ceiling_millionths=new.out()[1],
                          polynomial_sign_leaves=leaves))
    slack=(Q('68.229379')-58)*ln(29)-shift
    residual=slack-ln(Q(473,960))-30*ln(Q(377,763))
    assert residual.hi<Q('1.584')<ln(7).lo
    assert (slack-ln(Q(473,960))-24*ln(Q(377,763))).hi<0
    tmin=30-slack/ln(3)
    assert tmin.lo>48
    cases=[(t,144-2*t) for t in range(0,61,6) if t>=tmin.lo]
    assert cases==[(54,36),(60,24)]
    assert [next(j for j in range(1,7) if p**j%7==1) for p in (2,3)]==[3,6]
    print(json.dumps(dict(units='intervals in millionths unless labeled',character_upper=[x.out()[1] for x in order],
        M1_over_420=M1.out(),D1=D1.out(),comparisons=table,
        max_extra_log_cost=residual.out(),t_lower=tmin.out(),index_exponent_and_new_Sha3_dimension=cases),indent=2))


if __name__=='__main__': main()
