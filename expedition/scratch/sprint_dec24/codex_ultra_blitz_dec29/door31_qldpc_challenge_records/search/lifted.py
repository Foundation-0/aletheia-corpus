"""Screen normalized, small quasicyclic lifted products with a binomial check."""
from itertools import product
import math


def eliminate(v,b):
    while v and v.bit_length() in b:
        v ^= b[v.bit_length()]
    return v


def span(rows):
    b={}
    for v in rows:
        w=eliminate(v,b)
        if w:b[w.bit_length()]=w
    return b


def screen(m,l,b,exps):
    # The first column and first row can be set to shift zero by monomial
    # row and column rescaling. Both copies of B commute with these shifts.
    a=[[0]*3]+[[0,exps[2*i],exps[2*i+1]] for i in range(m-1)]
    n=(3+m)*l
    def bit(i,j):
        return 1<<(i*l+j%l)
    x=[sum(bit(j,t+a[i][j]) for j in range(3)) + bit(3+i,t)+bit(3+i,t+b)
       for i in range(m) for t in range(l)]
    z=[sum(bit(3+i,t-a[i][j]) for i in range(m)) + bit(j,t)+bit(j,t-b)
       for j in range(3) for t in range(l)]
    if any((u&v).bit_count()&1 for u in x[::l] for v in z):
        raise ValueError('commutation')
    sx,sz=span(x),span(z)
    k=n-len(sx)-len(sz)
    if k<12:
        return k,0
    # Test actual orbit supports in the two diagonal binomial blocks,
    # taking one translate of each. This is a bound, not a d claim.
    size=l//math.gcd(b,l)
    if size<=4:
        for i in range(m+3):
            v=sum(bit(i,t*b) for t in range(size))
            own,opp=(sx,z) if i<3 else (sz,x)
            if eliminate(v,own) and all(not ((v&r).bit_count()&1) for r in opp):
                return k,1
    return k,2

if __name__=='__main__':
    print('rows,lift,tested,positive_k,max_k,k12_with_short_witness,unresolved_k12')
    for m in (1,2,3):
        # d=5 target at n<=76. For 3x3 bases choose a bounded lift sweep.
        for l in range(2,min(76//(3+m),8 if m==3 else 19)+1):
            count=positive=best=excluded=unresolved=0
            for exps in product(range(l),repeat=2*(m-1)):
                for b in range(1,l//2+1):
                    k,why=screen(m,l,b,exps)
                    count+=1
                    positive+=k>0
                    best=max(k,best)
                    excluded+=why==1
                    unresolved+=why==2
            print(m,l,count,positive,best,excluded,unresolved,sep=',',flush=True)
