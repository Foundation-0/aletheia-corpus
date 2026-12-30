# exploration: compute ranks for candidate exact examples
from fractions import Fraction as F
def rank(M):
    M=[list(r) for r in M]; r=0; rows=len(M); cols=len(M[0])
    for c in range(cols):
        piv=None
        for i in range(r,rows):
            if M[i][c]!=0: piv=i;break
        if piv is None: continue
        M[r],M[piv]=M[piv],M[r]
        for i in range(rows):
            if i!=r and M[i][c]!=0:
                f=M[i][c]/M[r][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        r+=1
    return r
def jrank(P,Q,idx):
    rows=[[*P[i],*Q[i],F(1)] for i in idx]
    return rank(rows)-1
fifth=F(1,5)
P=[(F(-1),F(0),F(0)),(F(1),F(0),F(0)),(0,fifth,0),(0,0,fifth),(fifth,fifth,0),(0,fifth,fifth),(fifth,0,fifth)]
P=[tuple(F(x) for x in p) for p in P]
W=[(F(1,100),0,0),(0,F(1,100),0),(0,0,F(1,100)),(F(1,100),F(-1,100),0),(0,0,0)]
Q=[(F(-6,5),F(0),F(0)),(F(6,5),F(0),F(0))]+[tuple(F(11,10)*a+F(b) for a,b in zip(P[2+t],W[t])) for t in range(5)]
print("E4 jrank", jrank(P,Q,range(7)))
D=lambda A,a,b: sum((x-y)**2 for x,y in zip(A[a],A[b]))
print("E4 expansion min", min(D(Q,a,b)-D(P,a,b) for a in range(7) for b in range(a+1,7)))
# E1
cl=[(0,0,0),(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1)]
arms=[(2,0,0),(3,0,0),(0,2,0),(0,3,0),(0,0,2),(0,0,3)]
es=[(4,0,0),(0,4,0),(0,0,4)]
ws=[(0,F(1,2),0),(0,0,F(1,2)),(F(1,2),0,0)]
P1=[tuple(F(x) for x in p) for p in cl+arms+es]
Q1=[tuple(2*x for x in p) for p in P1[:13]]+[tuple(2*x+F(w) for x,w in zip(P1[13+a],ws[a])) for a in range(3)]
n=len(P1)
print("E1 N",n,"global jrank",jrank(P1,Q1,range(n)))
print("E1 expansion min", min(D(Q1,a,b)-D(P1,a,b) for a in range(n) for b in range(a+1,n)))
mx=0
for i in range(n):
    for j in range(i+1,n):
        if D(P1,i,j)>4: continue
        Nh=[k for k in range(n) if k in (i,j) or (D(P1,i,k)<=4 and D(P1,j,k)<=4)]
        mx=max(mx,jrank(P1,Q1,Nh))
print("E1 max local jrank", mx)
# E3 sequential
P3=[(2,0,0),(0,2,0),(0,0,2),(0,0,0),(1,0,0),(0,1,0),(0,0,1)]
P3=[tuple(F(x) for x in p) for p in P3]
Q3=[(F(3),F(0),F(0)),(F(0),F(3),F(0)),(F(0),F(0),F(3))]+P3[3:]
print("E3 jrank", jrank(P3,Q3,range(7)))
