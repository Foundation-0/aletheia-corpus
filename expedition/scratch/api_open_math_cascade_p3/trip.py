from functools import lru_cache
from itertools import product,combinations,permutations
from collections import Counter
@lru_cache(None)
def cube(n):
    W=list(product(range(3),repeat=n))
    A=[[sum(1<<i for i,u in enumerate(W) if u[j]==s) for s in range(3)] for j in range(n)]
    T=[[0]*len(W) for _ in W]
    for i,u in enumerate(W):
        for k in range(i):
            z=0
            for a,b,row in zip(u,W[k],A):
                if a!=b:z|=row[3-a-b]
            T[i][k]=T[k][i]=z
    return W,T
def bits(s):
    while s:
        b=s&-s;s-=b;yield b.bit_length()-1
def normalized(L,n):
    W=list(product(range(3),repeat=n))
    cols=list(zip(*(W[i] for i in L)))
    # canonicalize independently by sorting letter frequencies, breaking ties by prefix
    def visit(a,used):
        if len(used)==n:return tuple(sorted(a))
        best=None
        choices=[]
        for j,b in enumerate(cols):
            if j in used:continue
            for p in permutations(range(3)):
                c=tuple(3*x+p[y] for x,y in zip(a,b))
                key=tuple(sorted(c))
                if best==None or key<best:best=key;choices=[]
                if key==best:choices.append((c,used|{j}))
        return min(visit(*arg) for arg in choices)
    return visit([0]*len(L),set())
def splits(B,m,n):
    W,T=cube(n)
    k=m-len(B)
    if k<1 or k>m//3:return
    for a in range(k,len(B)//2+1):
        for A in combinations(B,a):
            if 2*a==len(B) and B[0]!=A[0]:continue
            D=tuple(i for i in B if i not in A)
            S=(1<<len(W))-1
            for side in (A,D):
                for x,y in combinations(side,2):
                    S&=T[x][y]
                    if not S:break
            yield A,D,S
def extensions(base,n,m):
    W,T=cube(n);out=set();total=0
    for B in base:
        for A,D,S in splits(B,m,n):
            k=m-len(B)
            def add(J,U):
                if len(J)==k:
                    yield A+tuple(i+len(W) for i in D)+tuple(i+2*len(W) for i in J);return
                for i in bits(U):
                    if U.bit_count()<k-len(J):return
                    U^=1<<i
                    rest=U
                    for j in B+J:rest&=T[i][j]
                    yield from add(J+(i,),rest)
            for L in add((),S):
                total+=1;out.add(normalized(L,n+1))
    return sorted(out)
def base3():
    W,T=cube(3)
    group=set()
    for k in [4,5,6]:
        for rest in combinations(range(1,27),k-1):
            if all(T[i][j]>>l&1 for i,j,l in combinations((0,)+rest,3)):
                group.add(normalized((0,)+rest,3))
    return sorted(group)
def dual(base,n,m):
    W,T=cube(n)
    hist=Counter()
    for B in base:
        for A,D,S in splits(B,m,n):
            k=m-len(B)
            # Partition admissible words into cliques of incompatibility.
            parts=[]
            for v in bits(S):
                for J in parts:
                    if all(any(T[w][v]>>i&1==0 for i in B) for w in J):
                        J.append(v);break
                else:parts.append([v])
            if len(parts)>=k:
                print(B,S.bit_count(),flush=True)
                for order in [list(bits(S))[::-1],sorted(bits(S),key=lambda v:sum(all(T[w][v]>>i&1 for i in B) for w in bits(S)),reverse=True)]:
                    parts=[]
                    for v in order:
                        for J in parts:
                            if all(any(T[w][v]>>i&1==0 for i in B) for w in J):
                                J.append(v);break
                        else:parts.append([v])
                    if len(parts)<k:break
            hist[(k,len(parts))]+=1
    return dict(hist)
if __name__=='__main__':
    B=base3();print(len(B),flush=True)
    C=[]
    for m in [6,7,8,9]:
        G=extensions(B,3,m);print(4,m,len(G),flush=True);C+=G
    print(5,11,dual(C,4,11),flush=True)
    F=[]
    for m in [9,10]:
        G=extensions(C,4,m);print(5,m,len(G),flush=True);F+=G
    print(6,14,dual(F,5,14),flush=True)
    H=extensions(F,5,13)
    print(6,13,len(H),flush=True)
    print(7,19,dual(H,6,19),flush=True)
