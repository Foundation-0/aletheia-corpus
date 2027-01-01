"""One combination of the three forces that does not see matter: J = 5/alpha_1 - 3/alpha_2 - 2/alpha_3, alpha_1 = (5/3) alpha_Y (one loop: a relation between the forces, M and v_R alone; idea and formula: Astra, round 2, derived again here).
d(1/alpha_i)/d ln mu = -b_i/2 pi ; b = -11/3 C(vectors) + 2/3 T(Weyl fermions) + 1/3 T(complex scalars)"""
from fractions import Fraction as F; import math
from fit import *; import data as D
def b(ferm=(),scal=(),gauge=(0,0,0)):      # fields (dim SU3, dim SU2, Y); gauge: C of U(1),SU2,SU3
    T=lambda d:F(1,2) if d>1 else F(0); out=[-F(11,3)*c for c in gauge]
    for L,w in((ferm,F(2,3)),(scal,F(1,3))):
        for c,l,Y in L:
            t3=(F(3) if c==8 else T(c))*l; t2=(F(2) if l==3 else T(l))*c; out[0]+=w*F(3,5)*Y*Y*c*l; out[1]+=w*t2; out[2]+=w*t3
    return out
J=lambda v:5*v[0]-3*v[1]-2*v[2]; h,t,s=F(1,2),F(1,3),F(1,6)
fam=[(3,2,s),(3,1,-2*t),(3,1,t),(1,2,-h),(1,1,1)]
print('part of each field in the slope of J'); 
for n,v in(('one family',b(fam)),('a Higgs doublet',b((),[(1,2,h)])),('a pair of weak doublets (partner of e_L, dark matter)',b([(1,2,h),(1,2,-h)])),('a pair of coloured singlets (partner of d_R)',b([(3,1,t),(3,1,-t)])),('a pair of coloured singlets with charge 2/3 (partner of u_R)',b([(3,1,2*t),(3,1,-2*t)])),('an octet (part of the top\'s partner)',b([(8,1,F(0))])),('a weak triplet',b([(1,3,F(0))])),('gluons and W',b(gauge=(0,2,3)))): print('   %-62s %s'%(n,J(v)))
# heavy vectors, each with its eaten scalar: -7 T_i each (complex vector)
WR=[-7*x for x in(F(3,5)*1,F(0),F(0))]; print('   %-62s %s'%('a heavy W of the right side (with the scalar it has eaten)',J(WR)))
P=predict(9.7892); z=P['z']; aY,a2,a3=D.INV if hasattr(D,'INV') else MEASF; Jm=3*aY-3*a2-2*a3; mt=173.1
def vR(M,x8,cW=z['WR'],cU=z['yt']):      # one loop: 2 pi J = 44 ln(M/mt) - 21 ln(M/mWR) + 4 ln(m8/mU) + 21 ln 2 - 2 ; m8 = x8 vR
    return math.exp((2*PI*Jm-44*math.log(M/mt)-4*math.log(x8/cU)-21*math.log(2)+2)/21+math.log(M))/cW
print('J measured %.1f +- %.1f ; J of the full running (two loops, all heavy fields) %.1f'%(Jm,2*.08,3*z['inv'][0]-3*z['inv'][1]-2*z['inv'][2]))
print('one loop: v_R = %.2f 10^11 GeV from the three forces, delta and the mass of the octet over v_R (%.2f) ; f_c = f_t: %.2f'%(vR(z['M'],max(z['parts'].values()))/1e11,max(z['parts'].values()),z['vR']/1e11))
j=(44*math.log(z['M']/mt)-21*math.log(z['M']/(z['WR']*z['vR']))+4*math.log(max(z['parts'].values())/z['yt'])+21*math.log(2)-2)/(2*PI); print('one loop: J = %.1f with v_R of f_c = f_t, %.2f %% off'%(j,100*(j/Jm-1)))
print('1/k = %.2f ; a pair of instantons of the one force 4 pi/alpha_U = %.2f ; smooth wormhole with f = k: %.1f to %.1f'%(1/z['k'],4*PI*z['aUi'],math.sqrt(1.5)/z['k'],PI*math.sqrt(6)/4/z['k']))
