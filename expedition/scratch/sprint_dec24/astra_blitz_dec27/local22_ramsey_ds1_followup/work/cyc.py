from itertools import combinations
def mask(x):
 return (1<<x)|(1<<(-x%36))
cycs=set()
for a,b,c in combinations(range(1,36),3):
 cycs.add(mask(a)|mask(b)|mask(c)|mask(b-a)|mask(c-b)|mask(c-a))
def clique(x,y,n):
 if n==0:return True
 while y.bit_count()>=n:
  u=y&-y;y^=u
  i=u.bit_length()-1
  if clique(x,y&((x<<i)|(x>>(36-i))),n-1):return True
 return False
def rec(x,i):
 if i==19:
  if x.bit_count()>=18 and not clique(x^((1<<36)-2),x^((1<<36)-2),10):
   print(x.bit_count(),x)
  return
 a=x|mask(i)
 if not any((a&y)==y for y in cycs):
  rec(a,i+1)
 if x.bit_count()+2*(18-i)>=18:rec(x,i+1)
rec(0,1)
