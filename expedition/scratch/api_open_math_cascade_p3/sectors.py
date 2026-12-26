from fractions import Fraction as Q
from math import comb
def harmonic(f,d=8):
    # interpolate polynomial on circle cosines from values at integers
    a=[f(Q(i)) for i in range(d+1)]
    b=[Q(1)];co=[0]*(d+1)
    for k in range(d+1):
        for i,v in enumerate(b):co[i]+=a[0]*v
        b=[(x-k*y)/(k+1) for x,y in zip([0]+b,b+[0])]
        a=[x-y for x,y in zip(a[1:],a)]
    return [sum(v*Q(comb(i,(i-j)//2),2**(i-int(j>0))) for i,v in enumerate(co) if i>=j and (i-j)%2==0) for j in range(d+1)]
def odd(h):
    return [0]+[sum(h[i]*(2 if i==0 else 1) for i in range(len(h)) if i==j-1)-sum(h[i] for i in range(len(h)) if i==j+1) for j in range(1,len(h)+2)]
def setup(t=Q(228,1000),e=Q(-754,1000)):
    u=(1-t*t)/(1+t*t);v=2*t/(1+t*t);b=2*u*u-1
    def h(x):return (x-b)**2*(x-e)**2
    def f(x):return ((x-e)/(b-e))**2*(3-2*(x-e)/(b-e))
    def g(x,k):return f(x)-k*(x-b)*((x-e)/(b-e))**2
    H=harmonic(lambda z:h(2*z*z-1))
    F=harmonic(lambda z:f(2*z*z-1))
    C=harmonic(lambda z:z*g(2*z*z-1,1/(4*u*u))/u)
    T=harmonic(lambda z:g(2*z*z-1,-1/(4*v*v))/v,6)
    B=harmonic(lambda z:z*g(2*z*z-1,1/(4*u*u)-1/(4*v*v))/(u*v),7)
    def sine(c):return [Q(x,2) for x in odd(c)][:9]+[0]*(7-len(c))
    R=[(a+c)/4 for a,c in zip(F,C)]
    I=[(a+c)/4 for a,c in zip(sine(T),sine(B))]
    return u,v,H,F,R,I
def moment(a,n):return n*a[0]-sum(a[i]*2**(i+1) for i in range(2,len(a),2))
def grid():
    u,v,H,F,R,I=setup()
    n=553
    p=moment(F,n);h=moment(H,n)
    print('millionths',*[round(x*10**6) for x in (u,v,h,p,(p-296)/h,(75-p/4)/h)])
    w=10**18
    def scaled(a):return [round(x*w) for x in a]
    A,B,C,D=map(scaled,(H,F,R,I))
    worst=0
    def dot(a,r):return sum(x*y for x,y in zip(a,r))
    for x in range(201):
        for y in range(201):
            if x*x+y*y>40000:break
            r=[w];s=[0]
            for j in range(8):
                r.append((r[j]*x-s[j]*y)//200)
                s.append((r[j]*y+s[j]*x)//200)
            a=dot(A,r);b=dot(B,r);c=dot(C,r)+dot(D,s)
            if b*h>(p-296)*a and (w*w-c)*1000000>worst*a:worst=(w*w-c)*1000000//a;spot=x,y
    print(worst,spot)
if __name__=='__main__':grid()
def abc():
    u,v,H,F,R,I=setup()
    A=[x+4*y for x,y in zip(R,H)]
    B=[Q(13,2)*x-y for x,y in zip(H,F)]
    return A,I,B
def test_grid():
    A,I,B=abc()
    def dot(a,b):return sum(x*y for x,y in zip(a,b))
    def ev(x,y):
        r=[1];s=[0]
        for j in range(8):
            r.append(r[j]*x-s[j]*y);s.append(r[j]*y+s[j]*x)
        return dot(A,r)+dot(I,s)-1,dot(B,r)
    for h in range(0,51,2):
        t=Q(h,50)
        x=(1-t*t)/(1+t*t);y=2*t/(1+t*t)
        print(h,*(round(k*10000) for k in (*ev(x,y),ev(t,0)[1],ev(0,t)[1])))
