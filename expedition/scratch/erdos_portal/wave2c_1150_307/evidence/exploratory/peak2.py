exec(open("peak.py").read().split("def run")[0])
def run(m):
 vals=[cheb(x,m) for x in range(-m,m+1)]
 good=[]
 for i in range(0,1<<16,2):
  a=[16-j-2*((i^(i>>j))&((1<<(16-j))-1)).bit_count() for j in range(1,16)]
  if all(sum(x*y for x,y in zip(a,row[1:]))<=8*m**15 for row in vals):
   good.append((i,sum(x*x for x in a)))
 print(len(good),Counter(y for x,y in good))
 F=10**10
 vals=[cheb(x,500) for x in range(-500,501)]
 def mx(i):
  a=[16-j-2*((i^(i>>j))&((1<<(16-j))-1)).bit_count() for j in range(1,16)]
  v=max((sum(x*y for x,y in zip(a,row[1:])),j) for j,row in enumerate(vals))
  return 16*F+2*v[0]*F//500**15,v[1]-500
 pk={x:mx(x) for x,y in good}
 for par in range(2):
  pool=sorted([x for x,y in good if x.bit_count()%2==par],key=pk.get)
  edges=[sum(1<<j for j,y in enumerate(pool[:i]) if (x^y).bit_count()==8) for i,x in enumerate(pool)]
  best=0
  def dfs(P,rows):
   nonlocal best
   if len(rows)>best:
    best=len(rows)
    if best>=11: print(best,pk[rows[0]],rows)
   while P.bit_count()+len(rows)>best:
    i=P.bit_length()-1
    P^=1<<i
    dfs(P&edges[i],rows+[pool[i]])
  for i,x in enumerate(pool):
   dfs(edges[i],[x])
   if best==16:
    print([ (x,pk[x]) for x in pool if pk[x][0]==pk[pool[i]][0] ])
    break
  print(par,best)
run(32)
