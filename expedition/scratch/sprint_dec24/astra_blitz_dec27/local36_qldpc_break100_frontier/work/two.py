from poly import *
def sub(v):
 a,b,c,d=v
 return (a+2*c+2*d,b+2*c+d)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def minus(x,y):return tuple(a-b for a,b in zip(x,y))
def seek(t,s,lim):
 _,c,f,m,_=data(t,0)
 opp=f['ZX'[s]]
 rows=[{j:sub(v) for j,v in row} for row in opp]
 cols=[[(i,v[j]) for i,v in enumerate(rows)if j in v]for j in range(c)]
 p={}
 for row in f['XZ'[s]]:
  v=sum(1<<q for q,_ in row)
  while v and v.bit_length() in p:v^=p[v.bit_length()]
  if v:p[v.bit_length()]=v
 def dfs(syn,path,left,blocked):
  if not syn:
   v=0
   for q,x in path:v^=1<<q
   while v and v.bit_length() in p:v^=p[v.bit_length()]
   if v:
    print('FOUND',t,s,path,v,flush=True)
    return True
   return False
  if not left or len(syn)>left*3:return False
  greedy=set()
  need=0
  for i,x in sorted(syn):
   options={(j,add(x,v))for j,v in rows[i].items()if j>=root}-blocked
   if not options:return False
   if options.isdisjoint(greedy):
    if not need:branch=options
    greedy|=options;need+=1
    if need>left:return False
  blocked=blocked.copy()
  for q,y in sorted(branch):
   blocked.add((q,y))
   if dfs(syn^{(i,minus(y,v))for i,v in cols[q]},path+[(q,y)],left-1,blocked):return True
 for root in range(c):
  start=(root,(0,0))
  if dfs({(i,minus((0,0),v))for i,v in cols[root]},[start],lim-1,{start}):return True
for d in range(3,14):
 print(d,flush=True)
 if any(seek(984,s,d) for s in (0,1)):break
