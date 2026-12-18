"""Selected real-linear sign and margin checks for setup, orientation and terminal cases."""
import sys
sys.path.insert(0, '.pkg')
from z3 import Reals, Q, Solver, And, Or, Not, Abs, unsat
qtr=Q(4999,100)
H=2*qtr
N=4*qtr
a=qtr-2
q=qtr-4
M=qtr-12
G=qtr-21
T=42
d,k,f,r,D,A,x,y,p,o,pi,beta,xi,chi,alpha,omega,nu,e,eta=Reals('d k f r D A x y p o pi beta xi chi alpha omega nu e eta')
W=H+k
b=k/2+8
b0=k/2+4
S=Solver()
S.add(f>0,f<2,r+f==2,A>=0,A<2*f,k>=0,k<=42)
def verify(name,premise,goal):
    S.push()
    S.add(*premise, Not(And(*goal)))
    if S.check()!=unsat:
        raise ValueError(name,S.model())
    S.pop()
    print('PASS',name)
def prices(expr,budget):
    return [expr-r>=budget,H-f-expr>=budget]
verify('setup reference margin',[x>=2,x<=a],[H-x-A-r>qtr-2,x+A-f>0])
verify('setup short bridge central',[D>=qtr,D<=qtr+2],[D-2*r>=qtr-4,H-D-2>=qtr-4])
verify('setup short bridge outer',[D>=qtr,D<=qtr+2,xi>-f,xi<=2],prices(H-D+xi,qtr-4))
verify('setup short witness',[x>=2,x<=(qtr+2)/2],[x+A-f<qtr-6,x+A-a<2])
verify('setup exceptional separation',[d>=H-T,d<=H-20,x>qtr-10,x<H-(qtr-4-T)],[Abs(x-d)<qtr-10])
verify('orientation short equal steps',[k<20,k>=10,d==H-k,D>q,D<W-qtr+8],[D<d,d-D<qtr-6])
verify('orientation short reversal',[k<20,k>=10,d==H-k,D>q,d-D>qtr-6-f],[D<q+f,qtr-2*r>q+f,qtr-2>q+f])
verify('orientation short now outer',[x>-qtr-6,x< -qtr-2+f],prices(-x-2,qtr-6))
verify('orientation short now central',[Abs(x-qtr+2)<r],prices(x+2,qtr-6))
verify('orientation long increment',[k>21,x>k-q,y<q-k],[x> -30,y<30,x-21> -qtr-4])
verify('orientation close geometry',[k>29,x>qtr+4,Abs(y-x)<Q(121,10)],[y>qtr-Q(81,10)])
verify('orientation wrap geometry',[k>29],[H-2*Q(121,10)>qtr-Q(81,10),2*(50+Q(121,10))<W,W-3*qtr+12-f<Q(401,100)])
verify('orientation prices',[xi>-f,xi<=2,Abs(chi)<r],prices(qtr+xi,qtr-4+r)+prices(qtr+chi,q)+[qtr-4-chi-r<=qtr+4+chi-f])
verify('orientation paired price central',[Abs(chi)<r],[(qtr-4+r)+(qtr-4-chi-r)+(qtr+chi-r)>=3*qtr-12+f])
verify('orientation paired price outer',[Abs(chi)<r],[(qtr-4+r)+(qtr-4-chi-r)+(qtr-f-chi)>=3*qtr-12+f])
verify('orientation discrepancy',[Abs(pi)>b-Q(1,5),Abs(pi)<=b,Abs(xi)<=6,xi<=6+A-2*f,xi+f>Q(78,10),x<2*f-A],[f>Q(18,10),A>Q(18,10)+f,x<Q(1,5),6+x-2*f<Q(26,10)])
verify('orientation junction',[alpha>M,Abs(pi)<=b,W/2-alpha-pi>k+Q(198,10)],[alpha<M+Q(1,5),pi< -b+Q(1,5)])
verify('orientation junction near end',[alpha<M+Q(1,5),p<=k/2+Q(46,10),pi< -b+Q(1,5)],[alpha+p+pi<35])
verify('orientation gap near large period',[k>Q(419,10)],[q+2*k+12<=W+Q(1,100)])
verify('terminal lambda',[e>=0,e<=4,eta>=0,eta<=(qtr+4)/2],[qtr-e-2-eta>0,qtr-4-3*e>G])
verify('terminal outer',[e>=0,e<=4,x> -f,y> -f,eta<=Abs(x),eta<=Abs(y),x+y<2+2*e+eta],[x<14,y<14,eta<2+2*e])
verify('terminal partner',[x<qtr+16,x>qtr-16,Abs(y)<=2],prices(x+y,qtr-20))
verify('terminal coefficient',[],[qtr-16-2>31,2*G>qtr+2,qtr-20>G,2*31>42+Q(198,10)])
