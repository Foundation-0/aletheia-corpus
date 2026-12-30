from search import *
def sidecheck(H,G):
 gs=[[i for i,row in enumerate(G) if q in row] for q in range(21)]
 seen={}
 def add(pattern):
  a=b=data=0
  for t,q in pattern:
   data^=1<<q
   for i in gs[q]:
    if t<G[i].index(q):a^=1<<i
    else:b^=1<<i
  if a==0:a,b=b,0
  prev=seen.setdefault((a,b),data)
  return prev^data
 for x in range(21):
  for t in [-1,*[G[i].index(x) for i in gs[x]]]:add([(t,x)])
 for row in H:
  for j in (2,3,4):
   err=add(list(enumerate(row))[:j])
   if err:return False
 return True
def mixed(X,Z):
 a=list(permutations(range(6)))
 count=[0,0,0]
 for p in a:
  H=[[row[i] for i in p] for row in X]
  for q in a:
   if not feasible(X,Z,p,q): continue
   count[0]+=1
   G=[[row[i] for i in q] for row in Z]
   if not sidecheck(H,G): continue
   count[1]+=1
   if not sidecheck(G,H):continue
   print(count,p,q);return H,G,p,q
 print(count)
if __name__=='__main__':
 for seq in [[1,3,2,6,4,5],[1,3,4,5,2,6],[1,5,2,3,4,6]]:
  print(seq)
  mixed(*checks(seq))
