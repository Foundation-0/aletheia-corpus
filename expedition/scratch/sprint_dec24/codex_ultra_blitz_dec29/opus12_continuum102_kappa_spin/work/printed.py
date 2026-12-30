from math import *
def Czero(Q):
    q=Q*Q; d=sqrt(1-q); r=1-d; R=1+d; s=(3+sqrt(1+8*d**2))/4; c1=d/r**3
    T=lambda y: -4*(1-q)**2/q**3*log(y)-(6+5/q-3/q**2)/y+(22+2/q)/(2*y**2)-(19+7*q)/(3*y**3)+3*q/y**4-2*q**2/(5*y**5)
    I0=-d**2/(4*r**2*(s-r))+d**2/(4*R**2*(R-s))-(d**2/(4*r**2))*(2/r-3/(2*d))-d/(8*R**2)+d*(3*d-1)/(4*r**3)*log(2*r**2*(s-r)/d)+d*(3*d+1)/(4*R**3)*log((R-s)/(2*d))+T(s)-T(r)
    return -(1-d)/(8*d)+(3*d-1)*(1+log(3*c1))/(12*d)+r**3*I0/(3*d**2), I0
for Q in (.5,.9,.99): print(Q,Czero(Q))
def spin(a,Q,I0=None):
    d=sqrt(1-a*a-Q*Q); r=1-d; A=r*r+a*a; B=atan(a/r)/(a*r)
    c1=B*((1-r**2)/(2*A)+1/4-A/(16*r**2))-d**2/(2*A**2)-1/(8*A)-1/(16*r**2)
    return c1,(Q**2*(B+1/A)-4*r**2/A)/(48*r**2*c1), -1/(24*r*c1)
for p in ((.6,0),(.3,0),(.9,0),(.3,.5),(.6,.5)): print(p,spin(*p))
