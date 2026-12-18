from math import comb
from collections import Counter
def cheb(x,m):
 a,b=1,x
 arr=[m**15]
 for i in range(1,16):
  arr.append(b*m**(15-i))
  a,b=b,2*x*b-m*m*a
 return arr
def run(m):
 vals=[cheb(x,m) for x in range(-m,m+1)]
 good=[]
 for i in range(0,1<<16,2):
  a=[16-j-2*((i^(i>>j))&((1<<(16-j))-1)).bit_count() for j in range(1,16)]
  if all(sum(x*y for x,y in zip(a,row[1:]))<8*m**15 for row in vals):
   good.append((i,sum(x*x for x in a)))
 print(len(good),Counter(y for x,y in good))
 for par in range(2):
  pool=[x for x,y in good if x.bit_count()%2==par]
  best=[]
  edges=[sum(1<<j for j,y in enumerate(pool[:i]) if (x^y).bit_count()==8) for i,x in enumerate(pool)]
  def dfs(P,rows):
   nonlocal best
   if len(rows)>len(best):best=rows[:]
   while P.bit_count()+len(rows)>len(best):
    i=P.bit_length()-1
    P^=1<<i
    dfs(P&edges[i],rows+[pool[i]])
  dfs((1<<len(pool))-1,[])
  print(par,len(best),best)
run(32)
