from itertools import permutations
def potential(f):
    n=len(f)
    B=1<<(n-1)
    d=[10**5]*(2*B)
    for i in range(n):d[1<<i]=0
    for _ in range(2*B+1):
        old=d[:]
        for s in range(2*B):
            to=sum(1<<j for j in {f[i] for i in range(n) if s>>i&1})
            d[s]=min([d[s],1+d[to],d[s^B]+(n+2 if s&B else -n)]+[d[s^(3<<i)]+1 for i in range(n-1) if (s>>i)&3 in (1,2)])
        if d==old:return d
if __name__=='__main__':
 for f in [(1,1),(2,2,1),(3,3,1,2),(3,3,2,1),(4,4,2,1,3),(4,4,2,3,1),(2,2,3,1)]:
    print(f,potential(f))
