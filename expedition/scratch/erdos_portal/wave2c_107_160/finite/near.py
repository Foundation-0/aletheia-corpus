from collections import Counter
from sys import argv
w="30674630115412770121704456523647623251350"
n=int(argv[1])
edges=[(x,x+d,x+2*d,x+3*d) for d in range(1,(n+2)//3) for x in range(n-3*d)]
nbr=[[e for e in edges if v in e] for v in range(n)]
cnt=Counter()
def check(e):
    a,b,d,f=e
    return len({c[a],c[b],c[d],c[f]})<3
def dfs(rem,bad,frozen):
    cnt[rem]+=1
    if not bad:
        print(rem,''.join(c),flush=True)
        raise SystemExit()
    if not rem:return
    seen=set()
    need=0
    first=None
    for e in sorted(bad):
        free=[v for v in e if v not in frozen]
        if len({c[v] for v in e if v in frozen})+len(free)<3:return
        if all(x not in seen for x in free):
            need+=3-len({c[x] for x in e})
            if need>rem:return
            seen.update(free)
        if first is None or len(free)<len(first):first=free
    for v in first:
        frozen=frozen|{v}
        old=c[v]
        rest={e for e in bad if v not in e}
        if rem==1 and rest:continue
        for col in '01234567':
            if col==old:continue
            c[v]=col
            dfs(rem-1,rest|{e for e in nbr[v] if check(e)},frozen)
        c[v]=old
seen=set()
pool=[]
for d in range(1,21):
 for a in range(41):
    c=[w[(a+j*d)%41] for j in range(n)]
    t=list(dict.fromkeys(c));z=tuple(t.index(x) for x in c)
    if z in seen:continue
    seen.add(z)
    bad={e for e in edges if check(e)}
    pool.append((len(bad),d,a,c,bad))
print(len(pool),Counter(x[0] for x in pool),flush=True)
for _,d,a,c,bad in sorted(pool):
    dfs(int(argv[2]),bad,set())
print(cnt)
