def run(n,cands,need):
    nodes=0;tests=0
    pc=[bin(i).count('1') for i in range(1<<n)]
    def go(prev):
        nonlocal nodes,tests; nodes+=1
        k=len(prev)
        if k==n: return sum(pc[x] for x in prev)<need
        res=True
        for m in cands:
            tests+=1
            if m>>k&1: continue
            if all((m>>i&1)==(r>>k&1) and pc[m&r]<=1 for i,r in enumerate(prev)):
                if not go(prev+[m]): res=False
        return res
    r=go([]); return r,nodes,tests
pc=lambda x: bin(x).count('1')
print(run(8,[m for m in range(256) if pc(m)==3],24))
print(run(6,[m for m in range(64) if pc(m)>=2],16))
print(run(6,[m for m in range(64)],16))
print(run(5,[m for m in range(32)],14), run(4,range(16),10))
print(run(7,[m for m in range(128)if pc(m)>=3],20))
