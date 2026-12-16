from fractions import Fraction as Q
from math import comb
from itertools import combinations
def solve(A,b):
    m=len(b)
    R=[list(map(Q,x))+[Q(y)] for x,y in zip(A,b)]
    for i in range(m):
        for j in range(i,m):
            if R[j][i]:
                R[i],R[j]=R[j],R[i]
                break
        else:return
        R[i]=[x/R[i][i] for x in R[i]]
        for j in range(m):
            if j!=i and R[j][i]:
                R[j]=[x-y*R[j][i] for x,y in zip(R[j],R[i])]
    return [r[-1] for r in R]
def lp(n):
 def K(i,j):
    return sum((-1)**h*comb(i,h)*2**(j-h)*comb(n-i,j-h) for h in range(j+1))
 B=[[-K(i,j) for i in range(1,n+1)] for j in range(1,n+1)]+[[2**(n-i) for i in range(1,n+1)]]
 b=[K(0,j) for j in range(1,n+1)]+[2**n]
 for k in range(1,6):
    for J in combinations(range(n),k-1):
        rows=J+(n,)
        for I in combinations(range(n),k):
            A=[[B[j][i] for i in I] for j in rows]
            x=solve(A,[b[j] for j in rows])
            if not x or min(x)<0 or any(sum(a[i]*z for i,z in zip(I,x))>w for a,w in zip(B,b)):continue
            y=solve(zip(*A),[1]*k)
            if not y or min(y)<0 or any(sum(B[j][i]*z for j,z in zip(rows,y))<1 for i in range(n)):continue
            print(n,I,x,rows,y,1+sum(x));return
for n in [8,9]:lp(n)
