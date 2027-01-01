from fractions import Fraction as F
import runpy
P=runpy.run_path('verify.py')
R=runpy.run_path('one.py')
for s,t in zip(('one','two','three','four','res'),('first','second','third','fourth','res')):
 if P[s]!=R[t]:raise ArithmeticError((s,t))
 print(s, t, 'exact rational difference = 0')
if P['sl0']+P['sl1']!=R['low']*(R['r']-R['l']) or P['sh']!=R['high']*(R['r']-R['l']):raise ArithmeticError
print('low fold and high fold each matched exactly')
print('ordinary global residual lower (chord)',float(P['minimum']-P['eps']))
print('ordinary global residual lower (tangent)',float(R['minr']))
def ln_bounds(x,n=18):
 z=(x-1)/(x+1);s=sum(2*z**(2*j+1)/(2*j+1) for j in range(n))
 return s,s+2*z**(2*n+1)/((2*n+1)*(1-z*z))
p,q=ln_bounds(F(6250,3629));l,u=ln_bounds(F(2))
if not F('2.50484990840')**2<8*p/u<8*q/l<F('2.50484990842')**2:raise ArithmeticError
if not 100000**51<2**40*58063**51 or not F(80**2,1020)<F('2.5049')**2:raise ArithmeticError
print('2.50484990840 < limiting coefficient < 2.50484990842')
print('PASS second scale gate')

