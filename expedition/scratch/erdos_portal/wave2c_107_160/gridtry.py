from itertools import combinations
from collections import Counter
def grid(n,k,tri=False):
    pts=[(x,y) for x in range(n) for y in range(n) if not tri or abs(x+y-n+1)<=n//2]
    N=len(pts)
    def det(i,j,r):
        x,y=pts[i]
        a,b=pts[j]
        c,d=pts[r]
        return (a-x)*(d-y)-(b-y)*(c-x)
    bad=[[sum(1<<r for r in range(i+1,N) if det(i,j,r)==0) for j in range(i)] for i in range(N)]
    counter=Counter()
    def gen(rem,t,chosen):
        counter[len(chosen)]+=1
        if not t:
            yield chosen
            return
        while rem.bit_count()>=t:
            i=(rem&-rem).bit_length()-1
            if n-pts[i][0] < (t+1)//2:return
            rem &= rem-1
            rest=rem
            for j in chosen:rest &= ~bad[i][j]
            yield from gen(rest,t-1,chosen+(i,))
    def hull(ps):
        def chain(li):
            h=[]
            for r in li:
                while len(h)>1 and det(h[-2],h[-1],r)<0:h.pop()
                h.append(r)
            return len(h)
        return chain(ps)+chain(ps[::-1])-2
    print(n,k,tri,N,flush=True)
    hist=Counter()
    for s in gen((1<<N)-1,k,()):
        h=hull(s)
        if h<7:
            for t in [7,6,5]:
                if h>=t or any(hull(c)==t for c in combinations(s,t)):
                    h=t
                    break
        if not hist[h]: print(h,[pts[i] for i in s],flush=True)
        hist[h]+=1
    print(hist,counter,flush=True)
for n,t,tri in [(5,10,0),(6,12,0),(7,14,0),(7,14,1),(7,13,1),(6,11,0),(5,9,0),(5,8,0),(7,13,0),(8,16,0)]: grid(n,t,tri)
