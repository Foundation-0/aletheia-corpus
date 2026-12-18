import itertools as it,sys,time
def types(d,k,anchor):
    for r in range(d,0,-1):
        if r+1-anchor>k or k>2**r-anchor: continue
        s=r+1-anchor
        # labels are odd subsets of s vertices in affine case
        pts=[i for i in range(1,2**s) if (anchor or i.bit_count()%2) and i.bit_count()>1]
        def cv(i):
            return i if anchor else i>>1
        base={cv(1<<j) for j in range(s)}
        for a in it.combinations(pts,k-s):
            # cheap invariant: columns sorted
            if any(tuple((v>>j)&1 for v in a)<tuple((v>>(j+1))&1 for v in a) for j in range(s-1)):continue
            yield base|set(map(cv,a))
def solve(d,k,anchor):
    global n
    N=1<<d
    dots=[sum(1<<v for v in range(1,N) if (v&p).bit_count()%2) for p in range(N)]
    def dfs(doms):
        global n
        n+=1
        if not doms:return []
        p=min(doms,key=lambda q:doms[q].bit_count())
        opts=doms[p]
        rest=doms.copy()
        del rest[p]
        while opts:
            c=opts&-opts
            opts^=c
            nxt={}
            for q,x in rest.items():
                D=dots[q^(0 if anchor else p)]
                if bool(c&D)==bool(anchor):
                    y=dots[p^(0 if anchor else q)]
                    x=x&~y if anchor else x&y
                    if not x:break
                nxt[q]=x
            else:
                sol=dfs(nxt)
                if sol!=None:return [(p,c.bit_length()-1)]+sol
    n=0
    start=time.time_ns()
    for t,A in enumerate(types(d,k,anchor),1):
        S=set(range(anchor,N))-A
        doms={}
        for p in S:
            opts=0
            for v in range(1,N):
                if anchor and not dots[p]&(1<<v):continue
                if not anchor and sum(not dots[q^p]&(1<<v) for q in S)>12:continue
                opts|=1<<v
            doms[p]=opts
        sol=dfs(doms)
        if sol:
            print('YES',d,k,anchor,t,n,sol,flush=True)
            return True
        if t%100==0: print('t',t,n,(time.time_ns()-start)//1000000,flush=True)
    print('NO',d,k,anchor,t,n,(time.time_ns()-start)//1000000,flush=True)
for a in types(5,7,0):
 print(a,[sum((v&x).bit_count()%2 for x in a) for v in range(1,32)])
for k in (9,10):
 for r in range(9,12):
    t=0
    for a in types(5,k,1):
        if all(sum((v&x).bit_count()%2 for x in a)<=k-4 for v in range(1,32)):
            t+=1
            if t==1:print(a)
    print(k,t)
    break
