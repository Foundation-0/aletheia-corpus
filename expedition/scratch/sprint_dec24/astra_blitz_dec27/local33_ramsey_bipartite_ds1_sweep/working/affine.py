from itertools import product,combinations
V=set(product(range(3), repeat=3))
def col(p,q):return (p[0]*q[0]+p[1]*q[1]-p[2]-q[2])%3
def maxcl(g,avail):
 a=set(avail);best=()
 while len(a)>len(best):
  v=min(a);a.remove(v)
  c=(v,)+maxcl(g,a&g[v])
  if len(c)>len(best):best=c
 return best
for c in range(3):
 h={i:{j for j in V-{i} if col(i,j)==c} for i in V}
 g={i:{j for j in V-{i} if len(h[i]&h[j])<3} for i in V}
 print(c,max(len(h[i]&h[j]) for i,j in combinations(V,2)),maxcl(g,V))
