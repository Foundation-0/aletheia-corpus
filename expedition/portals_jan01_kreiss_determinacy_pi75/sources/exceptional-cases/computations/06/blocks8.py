"""Read and verify the listed parabolic representations."""
from simple8 import *
from pathlib import Path
def sym(l,c=1,a=0):
 v=w(l);i=dot(v,d);k=(c-i)//2-a;r=twist(v,k)
 return (r,) if 2*k+i==c else (r,twist(v,c-i-k))
D1=sum((sym(i,1,a)*b for i,a,b in [(0,0,2),(7,0,4),(1,0,3),(2,0,3),(6,0,2),(3,0,1),(17,0,1),(5,0,1),(7,1,1),(2,1,1)]),())
E=sum((sym(l,2,a) for a,Ls in enumerate([[0,7,1,1,2,3,17,77,11,27,12,22],[0,1,11]]) for l in Ls),())
def edge(x,y):return y in mul(x,D)
def layers(a,c):
 return [[x for x in a if dot(x,d)==k] for k in range(c+2,c-3,-1)]
def serial(x,y,z):return ser(cut(x),cut(y),cut(z))
def C(q):return tuple(twist(tuple(b*z for z in F),i) for b in range(q+1) for i in range(q+1-b))
Q=((O,),C(1),(O,twist(w(1),-1),F,twist(w(2),-1),w(8),w(1)),C(2),C(3),C(4),D1,E,C(5))
def check(U):
    a,R=U
    for i,j in R:assert edge(a[i],a[j])
    T=defaultdict(dict)
    for i,j in R:
        for k,t in R:
            if k==j:plus(T[i,t],serial(a[i],a[j],a[t]),R[i,j]*R[j,t])
    assert not any(T.values())
def systemcards():
    result=[]
    for i,a in enumerate(Q):
        T=sum(layers(a,i-5),[]) if i in [6,7] else list(a)
        result.append((T,{}))
    for s in Path(__file__).with_name('arrows8.cert').read_text().splitlines():
        b,i,j,u=s.split()
        G=result[int(b)][1]
        k=int(i),int(j)
        assert k not in G and Fraction(u)
        G[k]=Fraction(u)
    return result
if __name__=='__main__':
    for i,card in enumerate(systemcards()):
        check(card)
        T,A=card
        for (a,b) in A:N(cut(T[a]),cut(T[b]))
        print(i,len(T),sum(map(dim,T)),len(A),flush=True)
