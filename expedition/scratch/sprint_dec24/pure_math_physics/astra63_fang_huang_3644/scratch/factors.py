from explore_fh3644 import seek
from itertools import combinations
def parts(n,m=1):
    if not n:yield ()
    for i in range(m,n+1):
        for x in parts(n-i,i):yield (i,)+x
def make(b):
    offset=len(b)
    if not b:yield 0;return
    x,*rest=b
    for I in combinations([i for i,v in enumerate(rest) if v],x):
        a=rest[:]
        m=0
        for i in I:
            a[i]-=1
            m|=1<<((offset-1)*(offset-2)//2+i)
        for z in make(a):yield m|z
def run(d,r,p):
 cnt=mx=sm=0
 for b in parts(2*d-r*p):
    if max(b or [0])>d:continue
    b=b+(0,)*p
    masks=[]
    for U in combinations(range(len(b)),p):
        deg=[x+r*(i in U) for i,x in enumerate(b)]
        masks.extend(make(deg))
    if not masks:continue
    cnt+=1;mx=max(mx,len(masks));sm+=len(masks)
    print('try',d,r,p,b,len(masks),flush=True)
    win=seek(masks,d)
    if win:print('WIN',d,r,p,b,win,flush=True)
 print('sum',d,r,p,cnt,mx,sm,flush=True)
for d in range(2,7):
 run(d,0,0)
 for r in range(2,d+1):
    run(d,r,1)
