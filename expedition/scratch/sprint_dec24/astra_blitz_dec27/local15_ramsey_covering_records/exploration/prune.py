from examine import *
import sys
def evaluate(a,K,removed):
 n=len(a)
 m=[sum(1<<i for i in s) for s in a]
 keep=(1<<n)-1-sum(1<<i for i in removed)
 for x in range(n): m[x]&=keep
 def dfs(V,k,R):
  if k==0:
   yield R;return
  while V.bit_count()>=k:
   b=V&-V;V-=b
   yield from dfs(V&~m[b.bit_length()-1],k-1,R|b)
 bad=list(dfs(keep,K,0))
 best=len(bad)+1
 def solve(bad,added):
  nonlocal best
  if len(bad)<best:
   best=len(bad)
   if best==0:print('found',removed,added,flush=True);sys.exit()
  candidates=[]
  for z in bad:
   can=[]
   for i,j in it.combinations([i for i in range(n) if z&(1<<i)],2):
    if not any(m[k]&m[j] for k in range(n) if m[i]&(1<<k)):can.append((i,j))
   if not can:return
   if not candidates or len(can)<len(candidates):candidates=can
   if len(can)==1:break
  for i,j in candidates:
   m[i]|=1<<j;m[j]|=1<<i
   solve([z for z in bad if not (z&(1<<i) and z&(1<<j))],added+[(i,j)])
   m[i]^=1<<j;m[j]^=1<<i
 solve(bad,[])
 return len(bad)
for name in sys.argv[1:]:
 n,p=map(int,name[1:].split('-'))
 for l in open(name):
  if int(l.split()[5])>500:continue
  print(l.strip(),flush=True)
  a=graph(l.split()[6:],p,n)
  print([evaluate(a,12,[i]) for i in range(0,n,p)])
