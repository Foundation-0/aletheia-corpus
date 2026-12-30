"""Single-cutter events computed without numerical wall volumes."""
from exact import F,cm,phi,d2,pairs,check,counts,dot,radical,power,diff,plus,scale
from random import Random

def state(D,R):
    a,b,c=D
    L=cm(a,b,c)
    S=4*a*R[0]-(a+R[0]-R[1])**2
    H=phi(a,b,c,*R)
    check(a>0 and L>=0,'realizable')
    if S<0 or (H>0 and H*H>L*S): return 0
    if S==0 or (H>0 and H*H==L*S): return 1
    return 2

def trace(p,q,R):
    x,y=([d2(a[i],a[j]) for i,j in pairs(a)] for a in (p,q))
    check(all(0<u<=v for u,v in zip(x,y)),'expansion')
    seq=[]
    for j in range(21):
        T=[F((20-j)*u+j*v,20) for u,v in zip(x,y)]
        seq.append(state(T,R))
    occupied=[i for i,z in enumerate(seq) if z]
    if occupied:
        check(all(seq[occupied[0]:occupied[-1]+1]),'no reappearance',p,q,R,seq)
        if not seq[0]: counts['birth']+=1
        if not seq[-1]: counts['death']+=1
    return seq

p=[(-1,0),(1,0),(0,0)]
q=[(-2,0),(2,0),(0,3)]
seq=trace(p,q,[2,2,F(3,2)])
check((seq[0],seq[4],seq[-1])==(0,2,0),'transient wall')
print('states on j/20, j=0..20',seq)
r=Random(10991)
for trial in range(1500):
    x=r.randrange(1,6)
    y=r.randrange(x,12)
    h=r.randrange(5)
    p=[(-x,0),(x,0),(r.randrange(-5,6),h)]
    if p[-1] in p[:2]: continue
    q=[(-y,0),(y,0),(p[-1][0],h+r.randrange(11))]
    if any(d2(p[i],p[j])>d2(q[i],q[j]) for i,j in pairs(p)): continue
    R=[F(r.randrange(1,200),r.randrange(1,5)) for _ in range(3)]
    trace(p,q,R)
print('PASS',dict(counts))
