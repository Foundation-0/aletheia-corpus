"""Search rational sign brackets for two conjugate pairs."""
from fractions import Fraction as Q

def params(m,l,a):
    # moments on each conjugate pair, divided by 2
    c=(-2-m*a)/l
    t=8+2*(m*a*a+l*c*c)
    u=(32+4*(m*a**3+l*c**3))/3
    L=(u-c*t)/(m*(a-c))
    R=(t-m*L)/l
    def f(x,y):return 8*x**4-8*x*x*y+y*y
    return c,L,R,128+m*f(a,L)+l*f(c,R)
if __name__=='__main__':
    for n in range(138,145):
        for m in range(45,95):
            l=n-m
            previous=None
            for i in range(550,900):
                a=Q(i,1000)
                c,L,R,z=params(m,l,a)
                if previous and previous*z<0 and max(L,R)<1 and a*a<L and c*c<R:
                    print(4*n,m,l,i,round(float(L),6),round(float(R),6))
                    break
                previous=z
