import random, sys
random.seed(int(sys.argv[1])); M=int(sys.argv[2]); T=int(sys.argv[3]); H=int(sys.argv[4])
best=0;bA=None
def ratio(A,M):
    mx=max(A); inB=bytearray(M+1)
    for a in A: inB[a::a]=b'\x01'*len(range(a,M+1,a))
    c=0; mind=None; r=0; arg=None
    for x in range(1,M+1):
        c+=inB[x]
        if x>=mx:
            if mind is not None:
                v=c*mind[1]/(x*mind[0]) if mind[0] else 0
                if v>r: r=v; arg=(mind[2],x)
            if mind is None or c*mind[1]<mind[0]*x: mind=(c,x,x)
    return r,arg
for t in range(T):
    k=random.randint(2,6); A=sorted(set(random.randint(2,H) for _ in range(k)))
    A=[a for a in A if not any(a%b==0 for b in A if b<a)]
    r,arg=ratio(A,M)
    if r>best: best=r; bA=(A,arg); print(best,bA,flush=True)
