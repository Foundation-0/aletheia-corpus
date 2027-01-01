import sys,time,functools,resource
sys.setrecursionlimit(20000)
start=time.process_time_ns()
N=int(sys.argv[1]) if len(sys.argv)>1 else 75
nodes=[(0,0,0),(0,0,1)]
index={v:k for k,v in enumerate(nodes)}
def node(a,b,c):
 t=a,b,c
 if t not in index:
  index[t]=len(nodes)
  nodes.append(t)
 return index[t]
@functools.lru_cache(None)
def union(i,j):
 if i==j or not i or not j:return i or j
 a,b,c=nodes[i];d,e,f=nodes[j]
 return node(union(a,d),union(b,e),c|f)
@functools.lru_cache(None)
def image(i,x,u,h,g):
 if i==0:return 0
 v=[0,0]
 for y in (0,1):
  j=nodes[i][y]
  t=(x+y+h)//2
  z=x+(y^t)+g
  d=image(j,y,u,t,z//2)
  if y==u and nodes[i][2]:d=union(d,1)
  v[z%2]=union(v[z%2],d)
 return node(*v,0)
@functools.lru_cache(None)
def count(i,k):
 if not i:return 0
 if k==0:return nodes[i][2]
 return min(N+3,count(nodes[i][0],k-1)+count(nodes[i][1],k-1))
i=1
for k in range(N):i=node(i,i,1)
wanted={n:max(n//2*2,n+(n-3).bit_length()-4) for n in range(3,N+1)}
def refresh(root):
 global nodes,index
 union.cache_clear()
 image.cache_clear()
 count.cache_clear()
 old=nodes
 nodes=[(0,0,0),(0,0,1)]
 index={v:k for k,v in enumerate(nodes)}
 remap={0:0,1:1}
 def visit(i):
  if i not in remap:
   a,b,c=old[i]
   remap[i]=node(visit(a),visit(b),c)
  return remap[i]
 result=visit(root)
 old.clear()
 return result
for t in range(1,max(wanted.values())+1):
 i=union(*[image(nodes[i][x],x,x,1,0) for x in (0,1)])
 for n,h in wanted.items():
  if t==h-1 or t==h:
   k=count(i,n)
   goal=2+((n-1)|1)
   assert k==goal if t==h else k>goal,(n,t,k,h)
 i=refresh(i)
 if t%10==0: print(t,len(nodes),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,time.process_time_ns()-start,flush=True)
print("done",N,time.process_time_ns()-start)
