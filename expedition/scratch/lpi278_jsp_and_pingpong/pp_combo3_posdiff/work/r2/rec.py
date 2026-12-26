from math import log
def D(S):
    return {tuple(a-b if a>b else 0 for a,b in zip(x,y)) for x in S for y in S}
def Sk(k,m):
    if k==0: return [(i,) for i in range(m)],m
    A,N=Sk(k-1,m)
    return [tuple(t+z*N for t in a)+tuple(t+(m-1-z)*N for t in b) for z in range(m) for a in A for b in A],N*m
for k,m in [(1,2),(1,3),(1,5),(1,8),(2,2),(2,3)]:
    S,_=Sk(k,m); d=len(D(S)); q=2**k
    pred=m
    for j in range(k): pred=pred**2+2*(m-1)*(2*m-1)**(2**(j+1)-1)
    print(k,m,len(S),m**(2*q-1),d,pred,log(d)/log(len(S)))
