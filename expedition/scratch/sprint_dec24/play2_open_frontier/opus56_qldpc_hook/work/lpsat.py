from lib import *
import sys
def lp(A,B,N):   # A,B lists of (row,col,volt) over Z_N
    E=[]
    rA=max(x[0] for x in A)+1;cA=max(x[1] for x in A)+1;rB=max(x[0] for x in B)+1;cB=max(x[1] for x in B)+1
    for g in range(N):
        for i,j,a in A:
            for k in range(rB): E.append(('X',(i,k,g),('L',j,k,(g+a)%N)))
            for l in range(cB): E.append(('Z',(j,l,g),('R',i,l,(g-a)%N)))
        for k,l,b in B:
            for i in range(rA): E.append(('X',(i,k,g),('R',i,l,(g+b)%N)))
            for j in range(cA): E.append(('Z',(j,l,g),('L',j,k,(g-b)%N)))
    return E
one=lambda ex:[(0,0,e) for e in ex]
cube=[(i,j,0) for i in range(4) for j in range(4) if i!=j]; K33=[(i,j,0) for i in range(3) for j in range(3)]
P4=[(i,j,0) for i in range(4) for j in (i,(i+1)%4)]
one1=lambda n:[(i,i,0) for i in range(n)]
C={'1,3 Z6':(one([0]),one([0,1,3]),6),'1,5 Z8':(one([0]),one([0,1,2,3,4]),8),'3,3 Z10':(one([0,1,2]),one([0,3,6]),10),'3,3 Z9':(one([0,1,2]),one([0,3,6]),9),
'cube x cube':(cube,cube,1),'cube x K33':(cube,K33,1),'cube x point':(cube,[(0,0,0)],1),'3,5 Z16':(one([0,1,2]),one([0,3,6,9,12]),16),'C4 x cube (even,odd)':(P4,cube,1),
'cube x 3 Z4':(cube,one([0,1,2]),4),'3,3 collide Z4':(one([0,1,2]),one([0,1,2]),4),'3,3 collide Z6':(one([0,1,2]),one([0,1,3]),6),'3,3 collide Z8 ':(one([0,1,2]),one([0,1,4]),8),'3,3 Z2xZ2 like Z12':(one([0,1,2]),one([0,1,6]),12)}
nm=sys.argv[1].replace("_"," ");A,B,N=C[nm]
m=len([1 for x in A if x[0]==0]);n=len([1 for x in B if x[0]==0]);E=lp(A,B,N)
print(nm,'m,n',m,n,'gates',len(E),end=' ',flush=True)
r=Sched(E,m+n).solve(); print('depth m+n:',r is not None,end=' ',flush=True)
r=Sched(E,m+n+1).solve(); print('depth m+n+1:',r is not None,flush=True)
