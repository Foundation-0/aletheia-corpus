from collections import Counter
from itertools import product
from fractions import Fraction as Q
def p3s():
 steps=Counter()
 for a,b,c,u,v,w in product(range(2),repeat=6):
  steps[tuple((i-a)*(j-u)%3 for i in (b,c) for j in (v,w))]+=1
 mass={(0,0,0,0):1}
 for k in range(1,17):
  nxt=Counter()
  for pattern,w in mass.items():
   for jump,b in steps.items():
    nxt[tuple((a+i)%3 for a,i in zip(pattern,jump))]+=w*b
  mass=nxt
  total=0
  for (a,b,c,d),w in mass.items():
   if ((1<<((a+d)%3))^(1<<a)^(1<<d)^(1<<((b+c)%3))^(1<<b)^(1<<c)) not in {0,7}: total+=w
  yield Q(total,64**k)

