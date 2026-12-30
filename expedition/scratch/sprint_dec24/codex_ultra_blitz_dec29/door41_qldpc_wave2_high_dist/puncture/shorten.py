from search import *
def first(slug,exclude=[]):
 n,k,d=map(int,slug.split('-')[:3])
 x,z=load(slug)
 for s,i in exclude:
  a,b=(x,z) if s=='X' else (z,x)
  a,b=puncture(a,b,i)
  x,z=(a,b) if s=='X' else (b,a)
  n-=1
 return n,k,d,x,z
def children(n,k,d,x,z):
 for s,a,b in [('X',x,z),('Z',z,x)]:
  for i in range(n):
   aa,bb=puncture(a,b,i)
   if len(aa)+len(bb)>n-1-k:continue
   if exact_log(aa,bb,n-1,d-1) or exact_log(bb,aa,n-1,d-1):continue
   xx,zz=(aa,bb) if s=='X' else (bb,aa)
   yield (s,i),(n-1,n-1-len(aa)-len(bb),d,xx,zz)
def dfs(slug,cap=3,maxiter=2000):
 best=int(slug.split('-')[0]);cnt=0
 def step(a,path):
  nonlocal best,cnt
  for move,res in children(*a):
   cnt+=1
   if cnt>maxiter:return
   n,k,d,x,z=res;seq=path+[move]
   if n<best:
    print('hit',n,k,d,seq,flush=True)
    best=n
    Path(f'{n}-{k}-{d}-w5-from-{slug}-'+('-'.join(f'{s}{i}' for s,i in seq))+'.json').write_text(json.dumps(doc(x,z)))
   if len(seq)<cap:step(res,seq)
   if cnt>maxiter:return
 step(first(slug),[])
if __name__=='__main__':dfs('96-6-7',8,50)
