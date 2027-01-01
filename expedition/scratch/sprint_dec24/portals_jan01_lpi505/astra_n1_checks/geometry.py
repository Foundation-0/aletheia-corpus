"""Exact curvature and Voronoi checks. Python standard library only."""
from fractions import Fraction as F
from itertools import product
from math import factorial

def atan_bounds(q):
    s=sum((-1)**i*q**(2*i+1)/(2*i+1) for i in range(16))
    return s,s+q**33/33

p,l=atan_bounds(F(1,5))
q,h=atan_bounds(F(1,239))
pi=(F('3.14159265358979323846'),F('3.14159265358979323847'))
assert pi[0]<16*p-4*h<16*l-4*q<pi[1]

def trig(x,j):  # j=0 for cosine and 1 for sine, Taylor alternating tail
    assert 0<=x<=2
    v=sum((-1)**i*x**(2*i+j)/factorial(2*i+j) for i in range(10))
    return v,v+x**(20+j)/factorial(20+j)
def cosd(x):
    return trig(x*pi[1]/180,0)[0],trig(x*pi[0]/180,0)[1]
def cut(x):
    n=10**17
    return F(x*n//1,n),F(x*n//1+1,n)
def check_angles(s,k,D,c_hi,n_hi,a_hi,passing):
    # a = cos(s), b = cos(s/(2 sin(k degrees)))
    s=F(s)
    a,A=trig(s,0)
    a,A=cut(a)[0],cut(A)[1]
    u,v=trig(k*pi[0]/180,1)[0],trig(k*pi[1]/180,1)[1]
    assert 0<u<=v<F(1,2)
    b,B=cut(trig(s/(2*cut(u)[0]),0)[0])[0],cut(trig(s/(2*cut(v)[1]),0)[1])[1]
    assert 0<b<=B<a<=A<1
    C=((a-B*B)/(1-B*B),(A-b*b)/(1-b*b))
    N2=(b*b*(1-A)/((1-b*b)*(1+A)),B*B*(1-a)/((1-B*B)*(1+a)))
    E=(a/(1+a),A/(1+A))
    for (low,high),limit,e in zip([C,N2,E],map(F,[c_hi,n_hi,a_hi]),[1,2,1]):
        assert 0<cosd(limit)[1]**e<low<=high<cosd(limit-F('0.001'))[0]**e
    c,n,a=map(F,[c_hi,n_hi,a_hi])
    assert a<n-F('0.001')
    for val,m in [(c*D,D),(4*n+a,5)]:
        assert val<360 if passing else val-F('0.001')*m>360
    print('s, half-angle, D, upper ends of 0.001-degree brackets (C,N,A), both pass:',
          s,k,D,c_hi,n_hi,a_hi,passing)

def lattice():
    # (a,b) stands for (a sqrt(3),b). Enumerate every shortest displacement.
    Q=lambda i,j:i*i-i*j+j*j
    assert all((Q(i,j)-(i+j)**2)%3==0 for i,j in product(range(3),repeat=2))
    assert 2*3-(-1)*1==7  # (2-w) times the basis 1,w
    units=[(i,j) for i,j in product(range(-1,2),repeat=2) if Q(i,j)==1]
    assert len(units)==6   # 4Q=(2i-j)^2+3j^2 (also by swapping)
    def rot(x):
        a,b=x
        return ((a-b)/2,(3*a+b)/2)
    def sub(x,y):return (x[0]-y[0],x[1]-y[1])
    def dot(x,y):return 3*x[0]*y[0]+x[1]*y[1]
    def orbit(x):
        t=[]
        for _ in range(6):
            t.append(x)
            x=rot(x)
        assert x==t[0]
        return t
    hex2=orbit((F(1,2),F(-1,2)))
    centers=orbit((F(1,2),F(0)))
    vs=orbit((F(5,4),F(-3,4)))
    assert set(vs)=={(F(5*i-j,4),F(-3*i+9*j,4)) for i,j in units}
    def selected(x):
        return min((dot(sub(x,y),sub(x,y)),y) for y in [(0,0)]+centers)[1]==(0,0)
    for v,p in zip(vs,hex2):
        diff=sub(v,p)
        assert dot(v,v)==F(21,4) and dot(diff,diff)==F(7,4)
        assert max(dot(diff,sub(z,p)) for z in hex2 if z!=p)==F(-1,4)
        assert dot(p,p)==1
        assert not(selected(tuple(a/2 for a in p)) and selected(tuple(-a/2 for a in p)))
    assert F(63,4)>9 and F(7,4)<4
    assert F(16,75)<F(7,15)**2 and F(14,15)<1 and F(112,25)>4
    print('Isbell: all six displacements, maximum off-vertex support -1/4, gap squared 7/4')

def curvature():
    # a=cos s, b=cos t. Use the minimum chord altitude h and
    # the distance d from the origin to the chord plane.
    a,b=F('0.94342'),F('0.83888')
    assert (a-b*b)/(1-b*b)>cosd(36)[1]
    assert a/(1+a)>cosd(F('60.960'))[1]
    assert b*b*(1-a)/((1-b*b)*(1+a))>cosd(F('74.755'))[1]**2
    assert F('60.960')+4*F('74.755')<360
    L2,T2=2*(1-a),2*(1-b)
    for base,side in [(L2,L2),(L2,T2)]:
        axis=side-base/4
        h2=base*axis/side
        d2=1-side**2/(4*axis)
        assert h2*d2>F('0.2857')**2 and 11*F('0.2857')>pi[1]
    assert b*b < (1+a)/2*trig(F('0.552'),0)[0]**2
    assert F('0.552')+9*F('0.2857')*(1+(1-a)/6)>pi[1]
    print('Graph distance to boundary <=10, from a center <=9')

if __name__=='__main__':
    lattice()
    curvature()
    check_angles('0.01',17,10,'34.002','73.002','60.001',True)
    check_angles('0.30',17,10,'35.452','74.439','60.753',True)
    check_angles('0.32',17,10,'35.659','74.643','60.858',True)
    check_angles('0.40',17,10,'36.647','75.606','61.351',False)
    check_angles('0.20',16,11,'32.677','74.674','60.333',True)
    check_angles('0.30',16,11,'33.554','75.538','60.753',False)
