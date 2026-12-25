"""Regression for the second inward pole after the level curve turns.

OpenAI Codex, reviewing Atharvsinh Jadav's G3-D argument in PR #1105.
The original height bound fails here. Check the replacement at the first
higher-mode distance (2 pi) against an interval enclosure of the height.
"""
from certify_G3_D_full_iv import make_params, solve_out_neg_E_D1, _check
from mpmath import iv
iv.dps = 50
R = iv.mpf
pi = iv.pi
n, c, j, r, p = 121800, 113, 198, 4, 7
u = R('.501')
t = pi - R('.001')
d = R(c) / r
a = pi*c/n
b = pi*j/n
s = iv.sin(b) / iv.sin(a+b)
kap = 2*pi*iv.sin(a+b)*iv.sin(b)/iv.sin(a)
tau = c*r*kap
_check(32 < tau < 40 and 28 < d < R('34.5'))
_check(r*j-c*p == 1 and r*kap < R('.45') and tau*tau/d < 60)
_check(c*kap**2 < 42 and d*tau**2 > 40)

def modulus_sq(x, y):
    v = s*iv.exp(-2*a*y)
    return 1+v**2-2*v*iv.cos(2*a*x)

def radial(x, y):
    return (R(r*n)/2)*iv.log(modulus_sq(u,0)/modulus_sq(x,y))+2*pi*p*c*y

def angle(x,y):
    v = s*iv.exp(-2*a*y)
    return r*n*iv.atan2(v*iv.sin(2*a*x),1-v*iv.cos(2*a*x))+pi*r*j-2*pi*p*c*(x+R('.5'))+t

def phase_on_level(y):
    lo, hi = R('.30'), R('.70')
    _check(radial(lo,y)>0 and radial(hi,y)<0)
    for _ in range(64):
        m=(lo+hi)/2
        test=radial(m,y)
        if test>0: lo=m
        elif test<0: hi=m
        else: raise ArithmeticError('undecided radial sign')
    return angle(R([lo.a,hi.b]),y)-pi

_check(3*pi<angle(u,0)<5*pi)
lo,hi=R('.10'),R('.22')
_check(phase_on_level(lo)>0 and phase_on_level(hi)<0)
for _ in range(34):
    mid=(lo+hi)/2
    value=phase_on_level(mid)
    if value>0: lo=mid
    elif value<0: hi=mid
    else: raise ArithmeticError('undecided phase sign')
Y=R([lo.a,hi.b])
_check(phase_on_level(lo)>0 and phase_on_level(hi)<0)
_check(radial(u,Y)>0 and radial(R('.51'),Y)<0)
E=2*pi*d*Y
_check(E<29)

# Original make_params(32,40,28,34.5), followed by cert_E_higher_D1.
r_lb=32/(R('.45')*R('34.5'))
_check(2<r_lb<3)
# r0_min=3, c_min=84, kap_hi=.15, r0ck2_hi=40^2/(28*3^2).
q=R('.15')/(2*pi)
A=q/(1-q*q/5)
S=iv.sin(A)/A
T=A/2
S_half=iv.sin(T/2)/(T/2)
cs=1/(24*(1-T*T/24))
cc=1/(2*(1-A*A/2))
C=(cc-(1-A*A/20)/6+cc+cc/4+cs+cs*cc*A*A)/(16*pi*pi*S**4)
K=12/(S_half**3*iv.cos(A)**3*(1-A*A/3))
delta=C*40**2/(28*3**2)
H=1+delta
_check(K*u**2-1>1)
low=1-(K*u**2-1)*delta
T_in=R('.31')*R('.15')**2/(2*pi*pi*S**2*iv.cos(A)**3)
T_lo=(T/2)*iv.cos(T/2)/iv.sin(T/2)
a_br=R('.50')*R('.15')/(pi*iv.cos(A))
T_s=R(2)**a_br/((1-a_br)**2*iv.cos(A)**2)
c50=T_lo*(iv.log(R('1.5'))-iv.log(1+T_in))/(R('.5')-T_in)*iv.sin(R('.51'))/R('.51')
Cquad=(3+H/low)*T_s*iv.sqrt(T_s/c50)
old=2*pi*iv.sqrt(2*pi*28*(R(28)/40)/Cquad)
_check(old>30)
G, _, _, bound = make_params(R(32), R(40), R(28), R('34.5'))
new = solve_out_neg_E_D1(G, u, u, bound, R(28)/40, R(28)*32, R(28), 2*pi)
_check(new.a > 0 and new.b < E.a and E.b < old.a)
print("Returning pole exponent", E)
print("Former lower bound", old)
print("Corrected lower bound at distance 2 pi", new)
