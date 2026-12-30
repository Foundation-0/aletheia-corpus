from collections import Counter,defaultdict
from math import prod, factorial
def init():
 G=defaultdict(dict)
 for line in open('t.txt'):
  v,*a,c=map(int,line.split())
  l=(c&-c).bit_length()-1
  if v<=107 and l<=7:
   h=tuple(sum(x>>i&1 for x in a) for i in range(7))
   G[v,l,h][tuple(a)]=c
 return G
def ck(t,cap,G):
 mult=sum(j-j.bit_count() for j in Counter(t).values())
 cost=240-sum(j.bit_count() for j in t)+mult
 lim=cap-cost
 sym=int(any(y%2 and c%2 for y,c in Counter(t).items()))
 T=tuple(sum(x>>i&1 for x in t) for i in range(7))
 print(t,cost,lim,sym,flush=True)
 # group in unordered pairs with minimal budget
 gs=[g for g in G if g[0]<=cap-mult-sym-103 and g[1]<=lim-sym]
 pairs=defaultdict(list)
 for id1,(v,l,h) in enumerate(gs):
  for w,k,j in gs[id1:]:
   if l+k+sym>lim or v+w+sym+mult>cap:continue
   c=0
   for x,y,z in zip(h,j,T):
    c=(x+y+c-z)//2
    if c<0:break
   else:
    a=(v,l,h)
    b=(w,k,j)
    if len(G[a])>len(G[b]):a,b=b,a
    pairs[a].append(b)
 print('pairs',len(pairs),sum(len(G[a]) for a in pairs),sum(len(f) for f in pairs.values()),flush=True)
 tot=0
 num=0
 n=Counter(t).most_common()[0][0]
 t=tuple(sorted((x for x in t if x!=n),key=lambda x:(x.bit_count(),x)))+(n,)*t.count(n)
 last=t.index(n)
 srt=tuple(sorted(t))
 masks=[1<<i for i in range(128)]
 cost_table=[[x.bit_count()+(y-x).bit_count()-y.bit_count() for x in range(y+1)] for y in t]
 for g1,bb in pairs.items():
  D={sum(masks[x] for x in b):(c*(1+int(g1!=g2))) for g2 in bb for b,c in G[g2].items() if all(x<=y for x,y in zip(b,srt))}
  if not D:continue
  limit=cap-mult-sym-g1[0]-min(g[0] for g in bb)
  for a,d in G[g1].items():
   if any(y>x for y,x in zip(a,srt)):continue
   def rec(i,uu,seen,sgn,slack,prev):
    nonlocal tot,num
    if i==last:
     if uu[-1]>n:return
     for x in uu:
      y=n-x
      p=masks[y]
      if seen&p:return
      if (seen>>y).bit_count()&1:sgn=-sgn
      seen|=p
     z=D.get(seen)
     if z:
      num+=1
      tot+=sgn*d*z
     return
    for k,x in enumerate(uu):
     if x>t[i]:break
     if i and t[i]==t[i-1] and x<prev:continue
     rem=slack-cost_table[i][x]
     if rem<0:continue
     y=t[i]-x
     p=masks[y]
     if seen&p:continue
     rec(i+1,uu[:k]+uu[k+1:],seen|p,-sgn if (k+(seen>>y).bit_count())&1 else sgn,rem,x)
   rec(0,a,0,1,limit,0)
 print('ans',num,cost+(tot&-tot).bit_length()-1 if tot else 'inf',tot%1024,flush=True)
 return tot
if __name__=='__main__':
 from ast import literal_eval
 G=init()
 for l in open('rank7'):
  if '[]' not in l:
   for t in literal_eval(l[l.index('['):]):ck(t,210,G)
