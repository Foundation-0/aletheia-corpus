from inspectg import *
import random
for n in [180,190]:
 a=read(n);U={i for i,b in enumerate(a) if len(b)<11}
 A=[b-U if i not in U else set() for i,b in enumerate(a)];mx=0
 for _ in range(20):
  s=[random.randrange(2) for i in range(n)]
  for it in range(15):
   for i in random.sample(range(n),n):
    if sum(s[j]==s[i] for j in A[i])*2>=len(A[i]):s[i]^=1
  e=sum(s[j]!=s[i] for i in range(n) for j in A[i])//2
  if e>mx:mx=e;res=s
 s=res;B=[set(j for j in b if s[i]==s[j]) for i,b in enumerate(A)]
 print(n,mx,c.Counter((len(A[i]),len(B[i])) for i in range(n)))
 X=set(range(n))-U;blocks=[]
 while X:
  Y={min(X)}
  while True:
   Z=Y|set.union(*(B[i] for i in Y))
   if Z==Y:break
   Y=Z
  blocks.append(Y)
  X-=Y
 print([(s[min(y)],len(y),sum(len(B[i]) for i in y)//2) for y in blocks])
 for i in sorted(U)[:12]:print(i,sorted(a[i]&U),[(s[j],k,len(B[j]),len(A[j])) for k,y in enumerate(blocks) for j in y&a[i]])
