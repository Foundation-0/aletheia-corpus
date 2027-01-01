from check import read
import struct,json
from itertools import combinations
from collections import Counter
def flip(F,i,j,t):
    if F[i][t]!=F[j][t]:return False
    b,c=(t+1)%3,(t+2)%3
    F[i][b]^=F[j][b];F[j][c]^=F[i][c]
    return True
def load():
    a=open('main0.delta','rb')
    F=[None]*96
    P=[]
    while a.read(1)==b'\x60':
        ids=[];old=F.copy()
        while (i:=a.read(1)[0])!=255:
            F[i]=struct.unpack('3I',a.read(12));ids.append(i)
        if len(ids)==96:continue
        i,j=ids
        t=next(t for t in range(3) if old[i][t]==old[j][t])
        if F[i][(t+1)%3]==old[i][(t+1)%3]:i,j=j,i
        P.append((i,j,t))
    print('last',len(P))
    # Last flip created a double match. Recover it from the preceding state.
    goal=Counter(read('drop_3447897613_74263.in'))
    for i,j in combinations(range(96),2):
        for t in range(3):
            if F[i][t]!=F[j][t]:continue
            for x,y in [(i,j),(j,i)]:
                G=list(map(list,F));flip(G,x,y,t)
                for u in [x,y]:
                    for v in range(96):
                        if u==v:continue
                        z=tuple(a^b if a!=b else a for a,b in zip(G[u],G[v]))
                        if sum(a==b for a,b in zip(G[u],G[v]))!=2:continue
                        if Counter(map(tuple,G))-Counter([tuple(G[u]),tuple(G[v])])+Counter([z])==goal:
                            return P+[(x,y,t)],u,v
def replay(P,u,v):
    F=list(map(list,read('96.in')))
    for m in P:
        if not flip(F,*m):return
    if sum(a==b for a,b in zip(F[u],F[v]))==2:
        F[u]=[a^b if a!=b else a for a,b in zip(F[u],F[v])]
        F.pop(v)
        return F
def prune(P,u,v):
    live={u,v};A=[]
    for m in reversed(P):
        if live.intersection(m[:2]):
            live.update(m[:2]);A.append(m)
    return A[::-1]
if __name__=='__main__':
    P,u,v=load();print(len(P),u,v)
    assert replay(P,u,v)
    # For each term track its presence as a bitset of time indices.
    F=list(map(list,read('96.in')))
    times=Counter();start={tuple(x):0 for x in F};history=[]
    for k,(i,j,t) in enumerate(P,1):
        a,b=tuple(F[i]),tuple(F[j])
        for x in (a,b):times[x]+=(1<<k)-(1<<start.pop(x))
        flip(F,i,j,t)
        c,d=tuple(F[i]),tuple(F[j]);start[c]=start[d]=k
        history.append((a,b,c,d,t))
    for x,k in start.items():times[x]+=(1<<(len(P)+1))-(1<<k)
    U,V=tuple(F[u]),tuple(F[v]);need={U,V};Q=[]
    while True:
        bits=times[next(iter(need))]
        for x in need:bits&=times[x]
        assert bits
        k=(bits&-bits).bit_length()-1
        if not k:break
        a,b,c,d,t=history[k-1]
        need.difference_update((c,d));need.update((a,b));Q.append((a,b,t))
    F=list(map(list,read('96.in')));P=[]
    for a,b,t in Q[::-1]:
        i=F.index(list(a));j=F.index(list(b));P.append((i,j,t));assert flip(F,i,j,t)
    u,v=F.index(list(U)),F.index(list(V))
    print('shortened',len(P),u,v)
    json.dump(dict(flips=P,reduce=[u,v]),open('path95.json','w'))
    F=replay(P,u,v);open('short95.in','w').write('95 25 25 25\n'+''.join('%d %d %d\n'%tuple(f) for f in F))
