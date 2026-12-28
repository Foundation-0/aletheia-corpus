from itertools import combinations
from collections import Counter
for p,s,t in [(37,3,6),(41,3,7),(53,3,9),(53,5,5),(41,4,4),(61,5,5)]:
 a=[sum(1<<z for z in {(i+x*x)%p for x in range(1,p)})for i in range(p)]
 def rec(b,i,k):
  if k==0:return Counter([b.bit_count()])
  c=Counter()
  for j in range(i,p):c.update(rec(b&a[j],j+1,k-1))
  return c
 print(p,s,t,{i:n*p//s for i,n in rec(a[0],1,s-1).items()})
