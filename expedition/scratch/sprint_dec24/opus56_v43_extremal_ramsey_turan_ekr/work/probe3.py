def run(n,lo,hi,need):
    nodes=tests=0; pc=[bin(i).count('1') for i in range(1<<n)]
    def go(prev):
        nonlocal nodes,tests; nodes+=1; k=len(prev)
        if k==n: return sum(pc[x] for x in prev)<need
        p=sum((r>>k&1)<<i for i,r in enumerate(prev)); res=True
        for h in range(1<<(n-1-k)):
            tests+=1; m=p+(h<<(k+1))
            if all(pc[m&r]<=1 for r in prev) and lo<=pc[m]<=hi: res&=go(prev+[m])
        return res
    return go([]),nodes,tests
print(run(6,2,5,16),run(8,3,3,24))
