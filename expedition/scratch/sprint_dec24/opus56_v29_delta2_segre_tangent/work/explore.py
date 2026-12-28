import itertools
def run(p, dims=(2,2,2)):
    a,b,c=dims
    IDX=[(i,j,k) for i in range(a) for j in range(b) for k in range(c)]
    def vecs(n,m): return list(itertools.product(range(m),repeat=n))
    def ten(u,v,w,m): return tuple(u[i]*v[j]*w[k]%m for i,j,k in IDX)
    r1=set(ten(u,v,w,p) for u in vecs(a,p) for v in vecs(b,p) for w in vecs(c,p))
    s2=set(tuple((x+y)%p for x,y in zip(s,t)) for s in r1 for t in r1)
    tan=set()
    for u in vecs(a,p):
     for v in vecs(b,p):
      for w in vecs(c,p):
       for A in vecs(a,p):
        for B in vecs(b,p):
         for C in vecs(c,p):
          tan.add(tuple((A[i]*v[j]*w[k]+u[i]*B[j]*w[k]+u[i]*v[j]*C[k])%p for i,j,k in IDX))
    S=s2|tan
    # reachability mod p^2
    q=p*p
    r1q=set(ten(u,v,w,q) for u in vecs(a,q) for v in vecs(b,q) for w in vecs(c,q))
    reach=set()
    for s in r1q:
        for t in r1q:
            z=[(x+y)%q for x,y in zip(s,t)]
            if all(x%p==0 for x in z): reach.add(tuple(x//p for x in z))
    print(p,dims,'r1',len(r1),'s2',len(s2),'tan',len(tan),'inter',len(s2&tan),'union',len(S),'reach',len(reach),'eq',reach==S, 'total',p**len(IDX))
    return S
for p in (2,3):
    S=run(p)
    # hyperdet and pencil
    def hd(t):
        A,B,C,D,E,F,G,H=t  # t000 t001 t010 t011 t100 t101 t110 t111
        return (A*A*H*H+B*B*G*G+C*C*F*F+D*D*E*E-2*(A*H*B*G+A*H*C*F+A*H*D*E+B*G*C*F+B*G*D*E+C*F*D*E)+4*(A*D*F*G+B*C*E*H))
    def q(t,s,u):
        A,B,C,D,E,F,G,H=t
        m=[(s*A+u*E),(s*B+u*F),(s*C+u*G),(s*D+u*H)]
        return (m[0]*m[3]-m[1]*m[2])%p
    allT=list(itertools.product(range(p),repeat=8))
    forb=[t for t in allT if t not in S]
    aniso=[t for t in allT if all(q(t,s,u)!=0 for s in range(p) for u in range(p) if (s,u)!=(0,0))]
    sq={x*x%p for x in range(1,p)}
    nonsq=[t for t in allT if hd(t)%p!=0 and hd(t)%p not in sq]
    hdodd=[t for t in allT if hd(t)%p!=0]
    print(' forbidden',len(forb),'aniso',len(aniso),set(forb)==set(aniso),'hd nonsquare',len(nonsq),set(nonsq)==set(forb),'hd!=0',len(hdodd))
