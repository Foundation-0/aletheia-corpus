"""Exact finite tests, including negative controls. Run with python3 -I -B."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb
from collections import Counter
import json

def check(ok, where):
    if not ok:
        raise ValueError(where)

def mul(A,B):
    out=set()
    for i,j in A:
        for k,l in B:
            out.symmetric_difference_update(((i+k,j+l),))
    return out

def pow2(A,n):
    b={(0,0)}
    while n:
        if n&1:
            b=mul(b,A)
        A=mul(A,A)
        n//=2
    return b

def translate(A):
    out=set()
    for i,j in A:
        out ^= mul(pow2({(0,0),(1,0)},i),pow2({(0,1),(1,0)},j))
    return out

def v(A):
    return min(i+2*j for i,j in A)

def degree(A,d):
    return max(i+d*j for i,j in A)

def threshold(g,pole,cap=None):
    """At each weight add every newly legal column. Bit XOR is elimination over F_2."""
    indices={(i,j):r for r,(i,j) in enumerate((i,j) for i in range(g) for j in range((g-i+1)//2))}
    piv={}
    bound=2*g
    cols=sorted((max(i+2*j,i+4*j-g) if pole else i+2*j,i,j)
                for i in range(bound+1) for j in range((bound-i)//2+1) if i+2*j>=g)
    for t,i,j in cols:
        if cap is not None and i+4*j>cap:continue
        row=0
        # (1+x)^i(y+x)^j, Lucas parity
        for a in range(i+1):
            if (a&i)!=a: continue
            for b in range(j+1):
                if (b&j)==b and a+j+b<g:
                    row ^= 1<<indices[a+j-b,b]
        while row:
            h=row.bit_length()-1
            if h not in piv:
                piv[h]=row
                break
            row ^= piv[h]
        else:
            return t
    return None

def witt():
    G={(0,2),(1,1),(2,1)}
    H={(0,1),(2,0),(3,0)}
    X={(1,0),(2,0)}
    res=[{(0,0)},X,H,G,mul(H,H)]
    table=[]
    for g in range(1,51):
        a,b=threshold(g,False),threshold(g,True)
        check((a,b)==((4*g+2)//3,(7*g+4)//5),('rank',g,a,b))
        for p,t,pole in [(mul(pow2(mul(G,H),g//5),res[g%5]),b,True),
                         (mul(pow2(G,g//3),res[g%3]),a,False)]:
            check(v(p)>=g and v(translate(p))>=g and degree(p,2)<=t and
                  (not pole or degree(p,4)<=t+g),('witness',g))
        if g in (1,2,3,4,5,6,9,10,11,12,15,20,24,25,26,36,40,50):
            table.append([g,a,b])
    count=0
    for g in range(1,21):
        for d in range(4*g+1):
            want=None if d<2*g else max((4*g+2)//3,(8*g-d+3)//4)
            check(threshold(g,False,d)==want,('region',g,d,want))
            count+=1
    return dict(independent_caps=count,checked_through=50,g_finite_pole=table,G_pole=degree(G,4))

def widths():
    cases=0
    for c in [2,3,10**38]:
        for M in range(2,46,2):
            for m in range(M//2,M+1):
                t=M-c*(M-m)
                if t<0: continue
                check(F(t,M)+F(M,m)<=2,(c,M,m))
                cases+=1
    # normalised b=1, minimizer gain coupled to width shrinkage
    for u,h,T,z in product([F(1,5),F(2,3),F(3)],repeat=4):
        cost=lambda x:(x*x/u+h*(x+T)**2)*(1+h*u)
        check(cost(-h*u*T/(1+h*u))==h*T*T<=cost(z),'Schur')
    # unpaired loss of information, equal weights and m/M in {1/2,1}
    check(F(3,4)*F(3,2)==F(9,8),'gap')
    return dict(retained=cases,schur=81,using_only_t_le_m='9/8',boundary_hu='1/3 is singular for Q-3S')

def spectral():
    n=0
    for d in range(1,33):
        c=F(1,4)
        for k in range(1,d+1):
            r=d-k
            rhs=2*k*c*c*F(d+2,r+2)
            for a in [0,F(-1,12),F(1,7)]:
                x=[k*c/(r+2)+a*(-1)**i for i in range(r)]
                check((sum(x)-k*c)**2+2*(sum(t*t for t in x)+k*c*c)>=rhs,'spectrum')
                if a==0: check((sum(x)-k*c)**2+2*(sum(t*t for t in x)+k*c*c)==rhs,'edge')
                n+=1
    return dict(spectra=n,d4_missing1='3/20',mean_identity_rank_one='outer products of (1,±1)')

def sparse():
    # fixed points of regular cyclic actions and S3; density model, no inference from bounded primes
    ans={}
    for d in range(2,9):
        fix=[sum((i+j)%d==i for i in range(d)) for j in range(d)]
        check(sum(fix)==d and fix[0]==d,'cyclic')
        ans[str(d)]=str(F(sum(t>0 for t in fix),d))
    from itertools import permutations
    fix=[sum(i==x for i,x in enumerate(p)) for p in permutations(range(3))]
    check(sum(fix)==6,'S3')
    # explicit dangerous example x²+1, complete residue search
    ps=[q for q in range(3,400) if all(q%k for k in range(2,q))]
    roots=[q for q in ps if any((x*x+1)%q==0 for x in range(q))]
    check(roots==[q for q in ps if q%4==1],'bad density')
    return dict(cyclic=ans,S3=sorted(fix),split_sample=[len(roots),len(ps)])

def residue(A,m):
    # multiplicities and sums mod m via O(n*m) DP
    N=[0]*m; S=[0]*m
    N[0]=1
    for a in A:
        N,S=([N[j]+N[(j-a)%m] for j in range(m)],
             [S[j]+S[(j-a)%m]+a*N[(j-a)%m] for j in range(m)])
    # minimum sum of squares at fixed count and sum in each coset
    low=0
    for j,(k,s) in enumerate(zip(N,S)):
        if not k: continue
        q,r=divmod((s-k*j)//m-comb(k,2),k)
        low+=sum((j+m*(q+i+(i>=k-r)))**2 for i in range(k))
    total=(2**len(A))*(sum(A)**2+sum(t*t for t in A))//4
    return low,total

def erdos():
    stats=Counter(); first=None
    for A in combinations(range(1,19),5):
        xs=[0]
        for a in A: xs+= [x+a for x in xs]
        good=len(set(xs))==len(xs)
        base,total=residue(A,1)
        check(total==sum(x*x for x in xs),'total')
        if base>total:
            check(not good,'base'); stats['base_kill']+=1; continue
        hits=[]
        for m in range(2,10):
            z,_=residue(A,m)
            if z>total:hits.append((m,z))
        if hits:
            check(not good,'false positive');stats['extra_kill']+=1
            if first is None:first=[A,base,total,hits[0]]
        elif good:stats['distinct']+=1
        else:stats['miss']+=1
    check(first is not None,'no extra kill')
    return dict(counts=dict(stats),first=first)

def cone():
    from math import gcd
    runs=sharp=0
    for d in range(2,25):
        for a in product(range(d),repeat=3):
            if gcd(d,*a)>1:continue
            if any(all((k*x)%d<=x for x in a) for k in range(2,d)): continue
            runs+=1
            top=2*d+2-sum(gcd(x,d) for x in a)
            check(sum(a)<=top,(a,d,top))
            sharp+=int(sum(a)==2*d-1)
    return dict(minimal=runs,sharp=sharp)

def krein():
    cases=0
    for alpha,b,d in product(range(1,6),range(6),range(5)):
        if alpha*alpha<=b*b+d: continue
        for x,y in product(range(-4,5),repeat=2):
            if x==y==0:continue
            # B=(3b/5,4b/5), a row of norm b
            n=x*x+y*y
            check(alpha*alpha*n-F(b*(3*x+4*y),5)**2>d*n,'krein')
            cases+=1
    # alpha^2=b^2+d leaves equality on the ray (3,4)
    check(4*25-F(3*3+4*4,5)**2==3*25,'strict')
    return dict(strict_cases=cases,boundary_vector=[3,4])

def main():
    print(json.dumps(dict(witt=witt(),widths=widths(),spectral=spectral(),sparse=sparse(),erdos=erdos(),cone=cone(),krein=krein()),indent=2))
if __name__=='__main__':main()
