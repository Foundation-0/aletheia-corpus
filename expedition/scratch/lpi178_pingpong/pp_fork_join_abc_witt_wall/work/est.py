from fractions import Fraction as F
from math import factorial,comb
L=F(69314718056,10**11)
G=F(57721566490,10**11)
def rt(x):
 return F((x*10**13)//1,10**13)
def ex(q):
 return rt(sum((-q)**j/factorial(j) for j in range(40)))
def ein(q):
 return rt(sum((-1)**(j-1)*q**j/(j*factorial(j)) for j in range(1,11)))
def calc(d,w,c):
    q=ex((d+w)*L)
    z=ex(w*L)
    v=ex((d+c-w)*L)
    t=(c-2*w)*L
    def term(j):
        return sum(comb(j,i)*((q*v)**i*t if j==2*i else ((q**(j-i)*v**i-v**(j-i)*q**i)/(j-2*i))) for i in range(j+1))
    I=sum((-1)**j*term(j)/factorial(j) for j in range(11))
    h=J=(d+w)*L-G+ein(q)
    for j in range(1,8):
        h=(ex(q)-q*h)/j
        J+=(-v)**j*h/factorial(j)
    P=ex(v)*sum(ein(rt(q*z**(k-1)))/k for k in range(2,150))
    return [(x*10**9//1) for x in [I,J,P,I-J-3*P,(I-J-3*P)/L]]
if __name__=='__main__':
 for d,w in [(6900,900),(6880,896)]:
    for C in range(11765,11781):
        print(d,w,C,calc(F(d,3200),F(w,3200),F(C,3200)))
