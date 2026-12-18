from collections import Counter
from sys import argv
w=''.join(open('seed97').read().split())
n=len(w)+2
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
        return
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
for p in range(3):
 for a in '01234567':
  for b in '01234567':
    c=list((a+b)[:p]+w+(a+b)[p:])
    dfs(int(argv[1]),{e for e in edges if check(e)},set(range(p))|set(range(n-2+p,n)))
 print(cnt,flush=True)
