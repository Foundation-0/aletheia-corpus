from itertools import product,permutations
P=list(permutations(range(3)))
def matrices(r):
 S=set()
 for a,b,c,d in product(range(r+1),repeat=4):
    N=((a,b,r-a-b),(c,d,r-c-d),(r-a-c,r-b-d,a+b+c+d-r))
    if min(map(min,N))<0 or max(map(max,N))==r:continue
    S.add(min(tuple(sorted(tuple(row[i] for i in pi) for row in M)) for pi in P for M in (N,list(zip(*N)))))
 for N in sorted(S,key=lambda N:max(map(max,N))):
    print(*(''.join(map(str,row)) for row in N),sum(x*x for row in N for x in row))
matrices(7)
