from fractions import Fraction as F
import itertools, random
def mm(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def kr(A,B): return [[a*b for a in ra for b in rb] for ra in A for rb in B]
def ad(A,B,s=1): return [[x+s*y for x,y in zip(r,q)] for r,q in zip(A,B)]
I=[[1,0],[0,1]];X=[[0,1],[1,0]];Z=[[1,0],[0,-1]]
A0,A1,B0,B1=kr(X,I),kr(Z,I),kr(I,X),kr(I,Z)
S=ad(mm(A0,ad(B0,B1)),mm(A1,ad(B0,B1,-1)))
Tb=ad(mm(A0,ad(B0,B1,-1)),mm(A1,ad(B0,B1)),-1)
Tc=ad(mm(A0,ad(B0,B1,-1)),mm(A1,ad(B0,B1)))
print("S2+Tbrief2",ad(mm(S,S),mm(Tb,Tb)));print("S2+Tfix2",ad(mm(S,S),mm(Tc,Tc)))
# distillation
def out15(p):
    t=1-2*p; return (1-15*t**7+15*t**8-t**15)/(2*(1+15*t**8))
def out5(p):
    r=1-2*p; return (1-2*r**3*(5-r*r)/(3+5*r**4))/2
def bis(f,lo,hi,n):
    for _ in range(n):
        m=(lo+hi)/2
        if f(m): lo=m
        else: hi=m
    return lo,hi
a,b=bis(lambda p:out15(p)<p,F(1,10),F(1,5),45);print("th15",float(a),float(b))
a,b=bis(lambda p:out5(p)<p,F(1,10),F(1,5),45);print("th5",float(a),float(b))
a,b=bis(lambda p:out15(p)<out5(p),F(1,100),F(141,1000),45);print("cross",float(a),float(b),float(out5(a)))
p1=out15(F(1,100));p2=out15(p1);print(float(p1),float(p2),len(str(p2.denominator)))
# D(u) quotient
D=[10,-2,-45,0,75,-30,-3,0,-5]
def divmon(D): # divide by (1-u): D=(1-u)Q -> Q_k = cumulative sum
    Q=[];s=0
    for c in D: s+=c;Q.append(s)
    return Q
print(divmon(D),divmon(divmon(D)[:-1]))
# weight enum brute
G=[[ (j>>i)&1 for j in range(1,16)] for i in range(4)]
cols=[j for j in range(1,16)]
from collections import Counter
C=Counter()
for e in range(1<<15):
    s=0
    x=e;k=1
    while x:
        if x&1:s^=k
        x>>=1;k+=1
    if s==0:C[bin(e).count('1')]+=1
print(sorted(C.items()))
