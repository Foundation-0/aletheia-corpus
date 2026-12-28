from inspectg import *
import random
for n in [160,180,128,145,190,136]:
 A=read(n);mx=0
 for _ in range(120):
  s=[random.randrange(2) for i in range(n)]
  for it in range(30):
   for i in random.sample(range(n),n):
    if sum(s[j]==s[i] for j in A[i])*2>=len(A[i]):s[i]^=1
  e=sum(s[j]!=s[i] for i in range(n) for j in A[i])//2
  if e>mx:mx=e;res=s
 s=res
 B=[set(j for j in b if s[i]==s[j]) for i,b in enumerate(A)]
 print(n,mx,sum(s),c.Counter((len(A[i]),len(B[i])) for i in range(n)))
 X=set(range(n))
 while X:
  Y={min(X)}
  while True:
   Z=Y|set.union(*(B[i] for i in Y))
   if Z==Y:break
   Y=Z
  print((s[min(Y)],len(Y),sum(len(B[i]) for i in Y)//2),end=' ')
  X-=Y
 print()
