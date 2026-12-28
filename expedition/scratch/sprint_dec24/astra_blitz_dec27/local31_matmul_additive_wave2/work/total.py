from lift import *
from collections import Counter
s=[list(zip(*[iter(map(int,line.split()))]*3)) for line in open('iu')]
l=Counter();out=open('totalter','w')
for i,x in enumerate(s):
 y=next(lift(x),None)
 if y:
  m=sum(t.bit_count()>1 for r in x for t in r)+6
  n=sum(t.bit_count() for r in x for t in r)
  l[m,n]+=1
  print(' '.join(str(t) for r in x for t in r),file=out)
print(l.total(),sorted(l.items())[:28])
