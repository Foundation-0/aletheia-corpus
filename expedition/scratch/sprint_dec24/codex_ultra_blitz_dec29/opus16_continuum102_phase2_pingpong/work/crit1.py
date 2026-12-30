import math,sys
from decimal import Decimal as D, getcontext
sys.path.insert(0,'.')
from asym import closed
getcontext().prec=60
def atan(x):
    n=0
    while x>D('0.1'): x=x/(1+(1+x*x).sqrt()); n+=1
    s=t=x; k=1
    while abs(t)>D(10)**-58: t=-t*x*x; k+=2; s+=t/k
    return s*2**n
def c1d(a,d):
    r=1-d; A=r*r+a*a; B=atan(a/r)/(a*r)
    return B*((1-r*r)/(2*A)+D(1)/4-A/(16*r*r))-d*d/(2*A*A)-1/(8*A)-1/(16*r*r)
def c2d(a,d):
    r=1-d;A=r*r+a*a;B=atan(a/r)/(a*r); q=lambda n,m:D(n)/m
    U=q(377,2048)*A/r**6-q(25,256)/r**5-q(15,64)/(r**4*A)-q(361,3072)/r**4+q(3,16)/(r**3*A*A)+q(35,384)/(r**3*A)-q(1,16)/(r*r*A**3)+q(7,32)/(r*r*A*A)+q(109,480)/(r*r*A)-q(1,8)/(r*A**3)-q(67,96)/(r*A*A)-q(1,8)/A**4+q(9,8)/A**3-q(287,1920)/A**2+q(1,2)*r/A**4-q(113,48)*r/A**3-q(3,4)*r*r/A**4+q(839,480)*r*r/A**3+q(1,2)*r**3/A**4-q(1,8)*r**4/A**4
    V=q(377,2048)*A*A/r**6-q(25,256)*A/r**5-q(15,64)/r**4-q(123,512)*A/r**4+q(3,16)/(r**3*A)+q(5,32)/r**3-q(1,16)/(r*r*A*A)+q(3,8)/(r*r*A)+q(37,128)/r**2-q(1,4)/(r*A*A)-q(3,4)/(r*A)+q(1,4)/A**3+q(3,4)/A**2+q(3,16)/A-q(1,2)*r/A**3-q(1,2)*r/A**2+q(1,16)*r*r/A**2+q(1,2)*r**3/A**3-q(1,4)*r**4/A**3
    return U+V*B-c1d(a,d)**2/2
def dc(a):
    lo,hi=D(0),a**4/5
    assert c1d(a,lo)<0<c1d(a,hi)
    for _ in range(150):
        m=(lo+hi)/2
        if c1d(a,m)<0: lo=m
        else: hi=m
    return lo
if __name__=="__main__":
    # Q=0 end
    lo,hi=D('.99'),D('.9999')
    for _ in range(170):
        m=(lo+hi)/2; 
        if c1d(m,(1-m*m).sqrt())>0: lo=m
        else: hi=m
    print('a_c(Q=0)=%.20s d=%.16s'%(lo,(1-lo*lo).sqrt())); amax=lo
    for a in ['.05','.1','.2','.3','.4','.5','.6','.7','.8','.9','.95','.99',str(amax)]:
        a=D(a); d=dc(a); Q2=1-a*a-d*d; Q=max(Q2,D(0)).sqrt(); f=closed(float(a),float(Q))
        print('a=%.6f d_c=%.12e d_c/a^4=%.8f Q=%.12f a/amax=%.10f c2=%.10g  c1chk %.1e'%(a,d,d/a**4,Q,a/(1-Q*Q).sqrt(),c2d(a,d),f['c1']))
    # uniqueness: number of sign changes in d at fixed a
    bad=0
    for i in range(1,100):
        a=D(i)/100; dm=(1-a*a).sqrt(); s=[c1d(a,dm*j/400)>0 for j in range(0,400)]; ch=sum(x!=y for x,y in zip(s,s[1:]))
        if ch!=1: bad+=1; print('a',a,'changes',ch)
    print('uniq bad',bad)
