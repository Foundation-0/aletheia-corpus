import sys,random
def groups(G):
    out=[(G,1,1)]
    for l in range(2,G):
        if G%l: continue
        m=G//l
        if m<2: continue
        for u in range(1,m):
            if pow(u,l,m)==1%m:
                if u==1 and __import__('math').gcd(m,l)==1: continue
                out.append((m,l,u))
    return out
def jobs(D,mode,ns,secs,rmax,rmin=1):
    J=[]
    for n in ns:
        for r in range(rmin,rmax+1):
            if n%r: continue
            g=groups(n//r)
            random.shuffle(g)
            for (m,l,u) in g[:6]:
                J.append(f"{m} {l} {u} {r} {D} {mode} {secs} {random.randrange(10**6)}")
    return J
random.seed(int(sys.argv[1]))
J=[]
for a in sys.argv[2:]:
    D,mode,lo,hi,step,secs,rmax,rmin=map(int,a.split(','))
    J+=jobs(D,mode,range(lo,hi+1,step),secs,rmax,rmin)
random.shuffle(J)
print("\n".join(J))
