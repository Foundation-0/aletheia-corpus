"""Exact Boolean moments and circuit checks. No scientific libraries."""
from math import comb
from itertools import combinations

def rank(rows):
    pivots = {}
    for r in rows:
        for j in range(len(r)):
            x = r[j]
            if not x:
                continue
            if j not in pivots:
                pivots[j] = r
                break
            q = pivots[j]
            r = [u*q[j]-v*x for u,v in zip(r,q)]
    return len(pivots)

def moments(f,m,k):
    # subset zeta transform over supersets
    a=list(f)
    for i in range(m):
        for x in range(1<<m):
            if not x>>i&1:
                a[x]+=a[x|1<<i]
    return [a[x] for x in range(1<<m) if x.bit_count()<=k]

def pair(m,t):
    k=m-2
    X=range(1<<m)
    def ray(j):
        return [(-1)**(x.bit_count()+t)*(x.bit_count()-j) for x in X]
    a,b=ray(t),ray(t+1)
    assert all((u>0)==(v>0) for u,v in zip(a,b))
    assert rank([a,b])==2
    supports=[]
    for j,f in enumerate((a,b),t):
        ms=moments(f,m,k)
        assert not any(ms) and len(ms)==2**m-m-1
        assert sum(f[x] for x in X if x & ((1<<(k+1))-1)==(1<<(k+1))-1)!=0
        zeros=[x for x in X if not f[x]]
        assert len(zeros)==comb(m,j)
        # Walsh complement leaves m+1 affine coefficients. Zero conditions have rank m.
        assert rank([[1]+[(x>>i)&1 for i in range(m)] for x in zeros])==m
        supports.append(len(f)-len(zeros))
    return sum(v>0 for v in a),supports,len(ms)

for k in range(2,12):
    m=k+2
    p,s,c=pair(m,m//2)
    assert p==min(pair(m,t)[0] for t in range(1,m-1))
    assert p==2**(m-1)-comb(m-1,(m-1)//2)
    print(f'k={k} m={m} moments per ray={c} common +={p} 3B/2={3*2**(k-1)} supports={s} nullity=1 each')

# Saturating Gray construction and a conservation / gradient control.
k,m=2,4
G=[0,1,3,2]
def label(x):
    return (G.index(x>>k) - ((x & 3).bit_count()%2))%4
def value(i,x):
    g,w=x>>k,x&3
    return (-1)**w.bit_count()*((g==G[i])-(g==G[(i+1)%4]))
rays=[[value(i,x) for x in range(16)] for i in range(4)]
assert all(not any(moments(f,m,k)) for f in rays)
assert all(sum(row)==0 and row[label(x)]==1 for x,row in enumerate(zip(*rays)))
assert rank(rays)==3
print('Gray m=4 k=2: 4 active rays of 4 wins, 16 exact point balances, rank 3')
# A primitive order-1 circuit on 3 bits. This is the Walsh O_3 after an affine relabel.
L=[2,-1,-1,0,-1,0,0,1]
H=[[(-1)**(s&x).bit_count() for x in range(8)] for s in (0,1,2,4)]
assert not any(moments(L,3,1)) and all(sum(a*b for a,b in zip(row,L))==0 for row in H)
assert rank([[u for u,v in zip(row,L) if v] for row in H])==4
def det(A):
    return 1 if not A else sum((-1)**j*v*det([r[:j]+r[j+1:] for r in A[1:]]) for j,v in enumerate(A[0]))
from collections import Counter
print('O_3 absolute minors',dict(Counter(abs(det([[row[j] for j in J] for row in H])) for J in combinations(range(8),4))))
from itertools import product
assert not any(all(sum(u*v for u,v in zip(row,z))==0 for row in H)
               for z in product(*[set([v//2,-((-v)//2)]) for v in L]))
print('O_3: no zero-drift coordinate rounding of L/2')
# For k>=2 Row2 is a circuit on k+2 bits, also an integer rounding obstruction.
for k in range(2,8):
    m=k+2
    L=[(-1)**x.bit_count()*((x&7).bit_count()-1) for x in range(1<<m)]
    assert not any(moments(L,m,k)) and {abs(v) for v in L}=={0,1,2}
    assert rank([[1]+[x>>i&1 for i in range(m)] for x,v in enumerate(L) if not v])==m
    assert sum(v>0 for v in L)==5*2**(k-2)
print('Row2: k=2..7, m=k+2, primitive circuit with coefficient 2')
# Stress the k=8 affine step up to coefficient permutations, sign flips
# of Boolean inputs, and overall orientation. Include all integral cuts.
from itertools import combinations_with_replacement
m=10
tally=Counter()
for w in combinations_with_replacement(range(5),m):
    # Count even and odd corners at each weighted sum by polynomial multiplication.
    hist=Counter({(0,0):1})
    for a in w:
        hist+=Counter({(s+a,1-par):n for (s,par),n in hist.items()})
    for t in range(sum(w)+1):
        zeros=hist[t,0]+hist[t,1]
        if zeros==1<<m: continue
        for sign in (1,-1):
            p=sum(n for (s,par),n in hist.items() if sign*(1-2*par)*(s-t)>0)
            tally['tested']+=1
            if w[0]:
                assert p>=386
                tally['at 386']+=p==386
            else:
                assert p*2+zeros==1<<m
                if p<384:
                    assert zeros>256
                    tally['zero coefficient and <384']+=1
print('m=10 w sorted in 0..4, integral cuts',dict(tally))
# Sharpness for the single-ray statement, without requiring either ray to be extreme.
for k in range(2,11):
    m=k+2
    a,b=[[(-1)**x.bit_count()*((x&1)+c*((x>>1)&1)) for x in range(1<<m)] for c in (1,2)]
    assert rank([a,b])==2 and all((x>0)==(y>0) for x,y in zip(a,b))
    assert sum(x>0 for x in a)==3*2**(k-1)
    assert not any(moments(a,m,k)) and not any(moments(b,m,k))
print('two compatible nonproportional arrays at 3B/2, k=2..10')
