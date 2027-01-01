"""E8 generation certificates. Use Python 3.12 and argument 8."""
from blocks8 import *
import json
rho=(1,)*n
rt=roots
def dominant(x,A):return all(x[i]>=0 for i in A)
def degree(x):return dot(x,d)
def anchors(j,s):
    # s/100 is the rational parameter.
    stack=[((),w(j+1))]
    R={}
    for word,v in stack:
        if v in R:continue
        b=tuple(1+s*c//100 for c in v)
        for i in reversed(word):b=sr(b,i)
        x=sub(b,rho)
        assert all(c>=0 for i,c in enumerate(x) if i!=j)
        R[v]=x
        for i in V:
            if v[i]>0:stack.append((word+(i,),sr(v,i)))
    assert len(set(R.values()))==len(R)==240
    return set(R.values())

@cache
def weyl_dim(x,A):
    R=makeRoots(A)
    return prod(dot(x,a)+sum(a) for a in R)//prod(sum(a) for a in R)

@cache
def longest(A):
    x=rho;word=[]
    while any(x[i]>0 for i in A):
        i=next(i for i in A if x[i]>0)
        x=sr(x,i);word.append(i)
    return word

@cache
def branch(x,A,B):
    # D_{w_A}=D_{w_B} D_{w_B w_A}. Evaluate the second factor first.
    assert dominant(x,A) and set(B)<=set(A)
    r=rho
    for i in longest(A)+longest(B):r=sr(r,i)
    word=[]
    while any(r[i]<0 for i in A):
        i=next(i for i in A if r[i]<0)
        r=sr(r,i);word.append(i)
    assert r==rho and len(word)==len(longest(A))-len(longest(B))
    C={x:1}
    for i in reversed(word):
        D=Counter()
        for u,m in C.items():
            if u[i]>=0:
                v=u
                for _ in range(u[i]+1):
                    D[v]+=m; v=sub(v,rt[i])
            else:
                v=sr(u,i)
                for _ in range(-u[i]-1):
                    v=sub(v,rt[i]); D[v]-=m
        C={u:m for u,m in D.items() if m}
    M=Counter()
    for u,m in C.items():
        b=bb(u,B)
        if b:M[b[0]]+=m*(-1)**b[1]
    assert all(v>=0 for v in M.values())
    assert sum(m*weyl_dim(u,B) for u,m in M.items())==weyl_dim(x,A)
    return +M

@cache
def tensor(a,b):
    R=Counter()
    for x,c in branch(b,V,L).items():
        for y,m in mul(a,x).items():R[y]+=m*c
    return R

@cache
def support(x,i):
    return any(bb(u) for b in dict.fromkeys(Q[i]) for u in mul(dual(x),b))

def nonzero_euler(x,i):
    M=Counter()
    for b in Q[i]:
        for u,m in mul(dual(x),b).items():
            pair=bb(u)
            if pair:
                z,h=pair
                M[z]+=(-1)**h*m
    print("Dual",i,label(x),[j for j in range(8) if support(x,j)],{z:h for z,h in M.items() if h},flush=True)
    return any(M.values())

def shift_allowed(x,A):
    return not any(support(x,i) for i in range(8) if i not in A)
def members(op,S,stage):
    tag,a,b=op
    if tag=='k':
        assert 0<=a<=8 and 0<=b<=28
        assert a<8 or stage==2 or stage==1 and b<=14
        return Counter(twist(x,b) for x in Q[a])
    assert tag=='r'
    x=tuple(a);v=w(b)
    assert x in S and dominant(v,V)
    return {twist(y,x[p]):m for y,m in tensor(cut(x),v).items()}
def entries(op):return [e[0] for e in op[2]] if op[0] =="p" else [op]
def replay(path,S,stage):
    D=Counter();A=set()
    for line in Path(__file__).with_name(path).read_text().splitlines():
        op=json.loads(line)
        tag=op[0]; D[tag]+=1
        if not stage and any(g[0]=='k' and g[1]==8 for g in entries(op)):
            print('Rectangular members',len(S),flush=True)
            stage=1
        if tag=='d':
            x,i=tuple(op[1]),op[2]
            assert stage==2 and x in S and twist(x,-1) in S
            assert i in range(8) and i not in A
            assert shift_allowed(x,A|{i}) and nonzero_euler(x,i)
            A.add(i)
        elif tag=='l':
            a,e=tuple(op[1]),op[2]
            assert a in S and e in [-1,1] and stage!=1
            b=twist(a,e)
            assert shift_allowed(b if e==1 else a,A)
            S.add(b)
        elif tag=='p':
            q=Fraction(op[1]);assert q==(2**40 if stage==2 else 2)
            T={}
            for source,r,s,c in op[2]:
                assert r<s
                for x,m in members(source,S,stage).items():
                    if x in S:continue
                    t=degree(x);assert t in [r,s]
                    T[x]=T.get(x,0)+m*Fraction(c)*(1 if t==r else -q)
            assert all(v>=0 for v in T.values())
            S.update(x for x,v in T.items() if v)
        else:
            U=set(members(op,S,stage))-S
            assert len({degree(x) for x in U})<=1
            S.update(U)
    print(path,D,len(S),'weights',flush=True)
if __name__=='__main__':
    S=set()
    replay('period8.cert',S,0)
    assert all(twist(x,15) in S for x in Q[8])
    print('Orthogonality test at J_15 passed.')
    S=set()
    replay('full8.cert',S,2)
    G={twist(x,14) for x in anchors(7,1449)}
    assert G<=S
    print('Generation verified.')
