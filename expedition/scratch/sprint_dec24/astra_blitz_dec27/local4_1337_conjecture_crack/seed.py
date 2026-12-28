def try_pair(m,a,b):
 d=[*range(1,m+1),a,b]
 b1=sum(1<<j for j in [0]+d)
 x=b1
 for _ in range(3):
  for i in [x]:
   for j in d:x |= i<<j
 L=(~x & (x+1)).bit_length()-1
 return (L-sum(d),L,a,b)
for m in range(1,22):
 print(m,max(try_pair(m,a,b) for a in range(m+1,4*m+2) for b in range(a+1,4*a+2)))
