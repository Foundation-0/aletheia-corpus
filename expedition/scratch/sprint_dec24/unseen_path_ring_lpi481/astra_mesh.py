"""Count collisions directly from a sparse list of periodic-pair candidates."""
from collections import Counter
from astra_pisot import graph


def scan(s,levels):
    _,V,G = graph(s)
    root = V.index((2,-1,0,0,1) if s else (0,-1,1,0,2))
    D = 1<<110
    t,r = D,2*D
    while r-t>1:
        m = (r+t)//2
        if m**3 < s*m*m*D + m*D*D + D**3:
            t = m
        else:
            r = m
    scale = D*D
    tb,tc = t*D,t*t
    def beta(v):
        a,b,c = v
        return c,a+c,b+s*c
    def inverse(v):
        a,b,c = v
        return b-a,c-s*a,a
    def raw(v):
        a,b,c = v
        return a*scale+b*tb+c*tc
    def floor(v):
        a,b,c = v
        if not (b or c):
            return a
        n,r = divmod(raw(v),scale)
        if min(r,scale-r) <= (abs(b)+4*abs(c))*D:
            raise ValueError("refine enclosure")
        return n
    def mul(u,v):
        return tuple(sum(x*y for x,y in zip(u,row)) for row in zip(v,beta(v),beta(beta(v))))
    def sub(u,v):
        return tuple(x-y for x,y in zip(u,v))
    deriv = (-1,-2*s,3)
    def center(u):
        n = raw(u)//raw(deriv)
        # Exact sign tests on u - n f' in the cubic order.
        while floor(sub(u,tuple(n*x for x in deriv))) < 0:
            n -= 1
        while floor(sub(u,tuple((n+1)*x for x in deriv))) >= 0:
            n += 1
        return n
    print('base',s,'q length prefixes candidates pair-cycle histogram surplus')
    for q in levels:
        h,power = 0,(1,0,0)
        while floor(power)<q:
            h,power = h+1,beta(power)
        g = tuple(q*x for x in V[root][:3])
        ng = tuple(-x for x in g)
        # Larger endpoint at the branch. Digit determined by the next memory.
        paths = {(root,(0,0,0))}
        for _ in range(3*h):
            paths = {(j,(c+int(V[j][3]>0 if s else V[j][3]==4),a+c,b+s*c))
                     for i,(a,b,c) in paths for j in G[i]}
        inv = (1,0,0)
        for _ in range(2*h):
            inv = inverse(inv)
        B = set()
        for w in {w for i,w in paths}:
            L = tuple(q*x for x in w)
            for _ in range(h):
                L = inverse(L)
            b0,c0 = center(sub(beta(L),tuple(s*x for x in L))),center(L)
            Bmax = 7 if s else 4
            for b in range(b0-Bmax,b0+Bmax+1):
                for c in range(c0-4,c0+5):
                    a = -floor((-L[0],b-L[1],c-L[2]))
                    z = (a,b,c)
                    # Twice the real part at the complex place has magnitude < 6.
                    if abs(3*a+s*b+(s*s+2)*c-floor(z)) >= 7:
                        continue
                    u = mul(inv,z)
                    if floor(u)<q and floor(sub(u,g))>=0:
                        B.add(u)
        def step(v):
            a,b,c = beta(v)
            return a-q*(floor((a,b,c))>=q),b,c
        edge = {}
        for u in B:
            x,y = u,sub(u,g)
            for k in range(1,6):
                x,y = step(x),step(y)
                gap = sub(x,y)
                w = x if gap==g else y if gap==ng else None
                if w in B:
                    edge[u] = w,k
                    break
        cycles,seen = Counter(),set()
        for u in edge:
            at,total = {},0
            while u in edge and u not in seen:
                seen.add(u)
                at[u] = total
                u,k = edge[u]
                total += k
            if u in at:
                cycles[total-at[u]] += 1
        surplus = sum(k*v for k,v in cycles.items())-s*int(q%2==0)
        print(q,3*h,len({w for i,w in paths}),len(B),dict(sorted(cycles.items())),surplus)


if __name__=='__main__':
    scan(0,list(range(1,13))+[19,23,35,40,59,100])
    scan(1,list(range(1,17))+[22,28])
