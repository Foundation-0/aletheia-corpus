from check import *
def lift(B,adj,t):
 src=next(iter(adj))
 known={src:(t,0)}
 Q=[src]
 while Q:
    u=Q.pop()
    s,x=known[u]
    for i,v in adj[u]:
        a=2*i+int(2*u[0]+s not in B[2*i])
        h=2*v[0]+int(2*v[0] not in B[a])
        x1=(x+B[a][h]-B[a][2*u[0]+s])%p
        if v not in known: known[v]=(h%2,x1);Q.append(v)
        elif known[v]!=(h%2,x1): return False
 return True
for a in [[59,66,299,330,333,176,395,96],[388,297,11,17,391,164,101,394]]:
 p=403 if a[0]==59 else 401
 B,_=make(8,p,0,a)
 print(sum(lift(B,adjacency8(J),t) for t in range(2) for J in itertools.combinations(range(8),4)))
 print(B)
