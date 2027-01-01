"""Compare the two generated relation algebras by simultaneous atom splitting."""
from itertools import product
from math import prod
from functools import cache
@cache
def S(t,b):
    if not b or b>t: return int(t==b)
    return S(t-1,b-1)+b*S(t-1,b)
def agrees(M,X,Y):
    # A hom is injective since top * nonempty * top = top.
    # The quotient Y keeps one representative per proposed J(I)-class.
    C=[{(i,j):(i==j,M[i][j],M[j][i]) for i in Z for j in Z} for Z in (X,Y)]
    while True:
        palette={}
        def refine(A,Z):
            def split(i,j):
                products=frozenset((A[i,k],A[k,j]) for k in Z)
                return palette.setdefault((A[i,j],products),len(palette))
            return {(i,j):split(i,j) for i,j in A}
        D=[refine(A,Z) for A,Z in zip(C,(X,Y))]
        if set(D[0].values())!=set(D[1].values()): return False
        if len(palette)==len(set(C[0].values())): return True
        C=D
def sweep(matrices):
    count=hits=trials=weighted=positive=extra=0
    for M in matrices:
        count+=1
        X=range(len(M))
        blocks={}
        for i,key in enumerate(zip(M,zip(*M))): blocks.setdefault(key,[]).append(i)
        sizes=tuple(map(len,blocks.values()))
        before=positive
        for b in product(*(range(t,0,-1) for t in sizes)):
            if b==sizes: continue
            trials+=1
            weight=prod(S(t,k) for t,k in zip(sizes,b))
            weighted+=weight
            Y=[i for B,k in zip(blocks.values(),b) for i in B[:k]]
            result=agrees(M,X,Y)
            if result: positive+=weight
            if result!=all(k>=min(t,3) for t,k in zip(sizes,b)):
                assert result and sorted(sizes)==[1]*3+[2]*4 and sorted(b)==[1]*4+[2]*3
                extra+=weight
        hits+=positive>before
    print('matrices, quotient tests, weighted tests, nonidentity, exceptions, hits:',count,trials,weighted,positive,extra,hits)
    return count,trials,weighted,positive,extra,hits
def partitions(n,lo=1):
    if not n: yield ()
    for k in range(lo,n+1):
        for p in partitions(n-k,k): yield (k,)+p
def matrix(labels,edge):
    return [tuple(edge(i,j) for j in labels) for i in labels]

a=sweep(matrix(range(n),lambda i,j:m>>(n*i+j)&1) for n in range(1,5) for m in range(1<<(n*n)))
b=sweep(matrix(range(n),lambda i,j:m>>((i-j)%n)&1) for n in range(1,9) for m in range(1<<n))
c=sweep(matrix([i for i,t in enumerate(p) for _ in range(t)],int.__eq__) for n in range(1,12) for p in partitions(n))
assert a==(66066,3100,3238,12,0,2)
assert b==(510,330,11298,10164,0,12)
assert c==(194,2402,1153169,1050920,4,113)
