import sys, time; sys.path.insert(0,'.')
from fractions import Fraction as Fr
from core import FP
from ec import *
F=FP(192)
t0=time.time()
for N,m,m2 in [(777,[1,1,0,-21,0],[1,1,0,84,105]),(1410,[1,1,1,-36,33],[1,1,1,114,393]),(1446,[1,0,0,-7,5],[1,0,0,-37,-85]),(1785,[1,1,0,-42,-81],[1,1,0,-37,-104]),(2145,[1,0,0,-50,-93],[1,0,0,-45,-120]),(2454,[1,1,0,-6,0],[1,1,0,24,30]),(2598,[1,1,1,-7,-7],[1,1,1,23,-19])]:
    for ai in (m,m2):
        E=EC(ai); tp=E.torsion_points(B=300); t=len(tp)+1
        C=1
        for c in E.tamagawa().values(): C*=c
        L=E.lam(F,N,2,xmax=60)
        Om=E.omega(F)
        print(N,ai,'t',t,'C',C,'L(1)',F.dec(2*L[0],15),'L2/2',F.dec(2*L[2],15),'Sha_an(r=0)',F.dec(F.div(2*L[0]*t*t,Om*C),15),'L2/(Om C/t^2)',F.dec(F.div(2*L[2]*t*t,Om*C),15), round(time.time()-t0,1))
