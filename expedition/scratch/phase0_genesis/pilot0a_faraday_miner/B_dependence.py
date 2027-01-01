"""An explicit low-period row dependence screens out the last B flag."""
from B_repro import make, coeff, rank
from time import process_time
start = process_time()
E = (1,0,1,0,1,0,1,0)
O = (0,1,0,-1,2,-1,2,1)
for n in range(4,65):
    u,v = coeff(*make(n))
    if n%8 in (0,2): pairs = [(1,0),(0,1)]
    elif n%2==0: pairs = [(1,0)]
    elif n%8 in (1,3): pairs = [(1,1)]
    else: pairs = [(1,-1)]
    vectors = []
    for a,b in pairs:
        c = [a*E[i%8]+b*O[i%8] for i in range(n)]
        d = [-x if i%4==2 else x for i,x in enumerate(c)]
        # (c+q d)^T (U-q V)=0 as an identity in Z[q].
        for j in range(n):
            assert sum(c[i]*u[i][j] for i in range(n))==0
            assert sum(d[i]*v[i][j] for i in range(n))==0
            assert sum(d[i]*u[i][j]-c[i]*v[i][j] for i in range(n))==0
        vectors.append((c,d))
    for q in (-2,2):
        assert rank([[x+q*y for x,y in zip(c,d)] for c,d in vectors])==len(pairs)
    print(n,len(pairs),'KILLED_TRIVIAL',pairs)
print('CPU_seconds',format(process_time()-start,'.6f'))
