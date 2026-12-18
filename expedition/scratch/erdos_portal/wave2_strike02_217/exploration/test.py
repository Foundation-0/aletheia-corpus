from itertools import combinations
from collections import Counter
import sys
def norm(p):
 a,b=p
 return a*a+a*b+b*b
def dist(p,q):
 return norm((p[0]-q[0],p[1]-q[1]))
def stats(X):
 def area(p,q,r):
  return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
 c=sum(not area(*t) for t in combinations(X,3))
 if c>3:return (c,-1)
 q=sum(not (norm(a)*area(b,c,d)-norm(b)*area(a,c,d)+norm(c)*area(a,b,d)-norm(d)*area(a,b,c)) for a,b,c,d in combinations(X,4))
 return c,q
def search(D,t,pal):
 points=[(a,b) for a in range(-2*D,2*D+1) for b in range(-2*D,2*D+1) if 0<norm((a,b))<=D]
 for q in points:
  if not 0<=q[1]<=q[0]:continue
  m=norm(q)
  P=[(0,0),q]+[p for p in points if norm(p)<=m and 0<dist(p,q)<=m]
  L=len(P)
  B=[[1<<dist(x,y) for y in P]for x in P]
  near=[sum(1<<j for j in range(i+1,L) if b[j]<=1<<m) for i,b in enumerate(B)]
  n=[0]*12
  def go(X,mask,avail):
   k=len(X)
   n[k]+=1
   if k==t:
    Y=[P[i] for i in X]
    h=Counter(dist(p,q) for p,q in combinations(Y,2))
    if pal==t-1 and sorted(h.values())!=list(range(1,t)):return
    a,b=stats(Y)
    if a<=3 and a+b<=3:print('hit',Y,a,b,dict(h))
    return
   while avail.bit_count()>=t-k:
    low=avail&-avail
    i=low.bit_length()-1
    avail-=low
    add=mask
    row=B[i]
    for j in X:add|=row[j]
    if add.bit_count()<=pal:
     go(X+[i],add,avail&near[i])
  go([0,1],1<<m,(1<<L)-4)
  print('layer',q,m,L,n,flush=True)
if __name__=='__main__':search(*map(int,sys.argv[1:]))
