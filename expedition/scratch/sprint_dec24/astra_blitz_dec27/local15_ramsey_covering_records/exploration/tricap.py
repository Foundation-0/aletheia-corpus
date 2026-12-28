import sys
a=open(sys.argv[1]).read().splitlines()
n=len(a)
B=[sum(1<<i for i,x in enumerate(l) if x=='3') for l in a]
def solve(masks):
 nodes=0
 M=0
 def go(p,r,d,ban):
  nonlocal nodes,M
  nodes+=1
  if d>M.bit_count():M=r
  while d+p.bit_count()>M.bit_count():
   v=p&-p;i=v.bit_length()-1;p-=v
   Z=0
   mm=masks[i]&r
   while mm:
    u=mm&-mm
    Z|=masks[u.bit_length()-1]
    mm-=u
   go(p&~(Z&masks[i]),r|v,d+1,0)
 go((1<<n)-1,0,0,0)
 print(nodes,M.bit_count(),[i for i in range(n) if M>>i&1])
solve(B)
