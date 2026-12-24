from sys import argv
from itertools import chain
from collections import Counter

def solve(c,k,h):
    n=len(c)
    edges=[(x,x+d,x+2*d,x+3*d) for d in range(1,(n+2)//3) for x in range(n-3*d)]
    nbr=[[] for x in c]
    fail=set()
    for e in edges:
        if len({c[p] for p in e})<3:fail.add(e)
        for j in e:
            nbr[j].append((e,*(p for p in e if p!=j)))
    frozen=[False]*n
    def visit(depth,bad):
        if not bad:
            out.add("".join(map(str,c)))
            return
        if depth==0:return
        cells={p:0 for e in bad for p in e if not frozen[p]}
        sz=0
        seen=set()
        for e in bad:
            a,b,l,r=e
            ok=[]
            for x in e:
                if frozen[x]:continue
                if len({c[y] for y in e if y!=x})<2:continue
                ok.append(x)
            if not ok:return
            if all(x not in seen for x in ok):
                sz+=1
                if sz>depth:return
                seen.update(ok)
            for x in ok:
                cells[x]+=1<<(4-len(ok))*4
        opt=max(cells,key=cells.get)
        chosen=max((e for e in bad if opt in e),key=lambda e:sum(frozen[x] for x in e))
        frozen2=[]
        for v in sorted((x for x in chosen if not frozen[x]),key=cells.get,reverse=True):
            frozen2.append(v)
            frozen[v]=True
            if len({c[y] for y in chosen if y!=v})<2:continue
            x=c[v]
            others={e for e in bad if v not in e}
            if depth==1 and others:continue
            dst=[others.copy() for _ in range(k)]
            for e,a,b,z in nbr[v]:
                ca,cb,cz=c[a],c[b],c[z]
                if ca==cb==cz:
                    for s in dst:s.add(e)
                elif ca==cb or ca==cz or cb==cz:
                    dst[ca].add(e)
                    dst[cb].add(e)
                    dst[cz].add(e)
            for y in sorted(range(k),key=lambda i:len(dst[i])):
                if y!=x and chosen not in dst[y]:
                    c[v]=y
                    visit(depth-1,dst[y])
            c[v]=x
        for x in frozen2:frozen[x]=False
    visit(h,fail)

seed={7:'012021344506046621254653305016331264412264605405653312330554112532240161464230',8:''.join(open('seed97').read().split())}
k,r,d=map(int,argv[1:])
s=seed[k][::r]
inputs=[s]
for n in range(len(s)+1,120):
 out=set()
 for x in inputs:
  for i in range(k):solve(list(map(int,x))+[i],k,d)
 print(n,len(out),min(out,default=None),flush=True)
 if not out:break
 inputs=sorted(out)
