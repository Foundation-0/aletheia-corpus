from fractions import Fraction as Q
class R3:
    __slots__=("a","b")
    def __init__(s,a,b=0): s.a=Q(a); s.b=Q(b)
    def __add__(s,o): o=o if isinstance(o,R3) else R3(o); return R3(s.a+o.a,s.b+o.b)
    __radd__=__add__
    def __sub__(s,o): o=o if isinstance(o,R3) else R3(o); return R3(s.a-o.a,s.b-o.b)
    def __rsub__(s,o): return R3(o)-s
    def __mul__(s,o): o=o if isinstance(o,R3) else R3(o); return R3(s.a*o.a+3*s.b*o.b, s.a*o.b+s.b*o.a)
    __rmul__=__mul__
    def conj(s): return R3(s.a,-s.b)
    def norm(s): return s.a*s.a-3*s.b*s.b
    def inv(s): n=s.norm(); return R3(s.a/n,-s.b/n)
    def __truediv__(s,o): o=o if isinstance(o,R3) else R3(o); return s*o.inv()
    def sign(s):
        a,b=s.a,s.b
        if a>=0 and b>=0: return 0 if (a==0 and b==0) else 1
        if a<=0 and b<=0: return -1
        if a>0: return 1 if a*a>3*b*b else -1
        return 1 if 3*b*b>a*a else -1
    def __repr__(s): return f"({s.a})+({s.b})r3"
def dec(x,k=10):
    # bracket via pell
    A,B=1,0
    for _ in range(40): A,B=2*A+3*B,A+2*B
    lo_r3,hi_r3=Q(3*B,A),Q(A,B)
    lo = x.a + (x.b*lo_r3 if x.b>=0 else x.b*hi_r3)
    return float(lo)
y=R3(2,-1)
a={6:Q(-450),7:Q(-2184),8:Q(-6246),9:Q(-13632),10:Q(-231931,9),11:Q(-132776,3),12:Q(-5104045,72)}
P=R3(0)
yk={0:R3(1)}
for k in range(1,40): yk[k]=yk[k-1]*y
for k,c in a.items(): P=P+c*yk[k]
print("P12",P,dec(P))
r11=a[12]/a[11]; print("r11",r11,float(r11))
for k in range(6,12): print(k,float(a[k+1]/a[k]), float(-a[k]/k**5))
print(float(-a[12]/12**5))
A12=-a[12]
def Tratio(rh): return A12*yk[12]*(rh*y)/(1-rh*y)
T=Tratio(r11); print("Tratio",dec(T), "lower",dec(P-T), (P-T+Q(74,100)).sign())
# critical rho*
M=P+Q(74,100)
# P - A12 y^12 rho y/(1-rho y) = -74/100  => A12 y^12 rho y = M (1-rho y) => rho y (A12 y^12 + M) = M
rs=M/(y*(A12*yk[12]+M)); print("rho*",dec(rs))
# poly hypothesis
E5=y*(1+26*y+66*y*y+26*yk[3]+yk[4])/((1-y)*(1-y)*(1-y)*(1-y)*(1-y)*(1-y))
pre=R3(0)
for n in range(1,13): pre=pre+n**5*yk[n]
T5=E5-pre; print("T5",dec(T5)); Cs=M/T5; print("C*",dec(Cs))
