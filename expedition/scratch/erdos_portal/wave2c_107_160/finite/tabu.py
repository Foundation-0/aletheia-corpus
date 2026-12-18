from sys import argv
from random import Random

def run(seq,k,seed,nsteps):
 r=Random(seed)
 n=len(seq)
 q=[1<<int(y) for y in seq]
 table=[[] for _ in range(1<<k)]
 for i in range(1<<k):
    z=i.bit_count()
    table[i]=list(range(k)) if z==1 else [j for j in range(k) if i>>j&1] if z==2 else []
 nbr=[[] for _ in q]
 edges=[(x,x+d,x+2*d,x+3*d) for d in range(1,(n+2)//3) for x in range(n-3*d)]
 bad=set()
 for i,e in enumerate(edges):
    for v in e:
        nbr[v].append((i,*(p for p in e if p!=v)))
    if len({q[p] for p in e})<3:bad.add(i)
 best=100
 tabu=[[0]*k for _ in q]
 vals=range(k)
 for t in range(1,nsteps+1):
    if len(bad)<best:
        best=len(bad)
        print(t,best,''.join(str(y.bit_length()-1) for y in q),flush=True)
        if not best:return
    cells={v for i in bad for v in edges[i]}
    choices=[]
    score=100
    for v in cells:
        count=[0]*k
        for _,x,y,z in nbr[v]:
            for a in table[q[x]|q[y]|q[z]]:
                count[a]+=1
        v0=q[v].bit_length()-1
        baseline=count[v0]
        for a in vals:
            value=count[a]-baseline
            if value>score or a==v0 or (tabu[v][a]>t and len(bad)+value>=best):continue
            if value<score:score=value;choices=[]
            choices.append((v,a))
    if not choices:continue
    v,a=r.choice(choices)
    tabu[v][q[v].bit_length()-1]=t+r.randrange(5,16)
    q[v]=b=1<<a
    for e,x,y,z in nbr[v]:
        if (q[x]|q[y]|q[z]|b).bit_count()<3:bad.add(e)
        else:bad.discard(e)

seed={7:'012021344506046621254653305016331264412264605405653312330554112532240161464230',8:open('repair81.out').read().splitlines()[-1]}
k,r,d=map(int,argv[1:])
s=seed[k][::r]
run(s+str(d%k),k,d,600000)
