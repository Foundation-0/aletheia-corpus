import itertools as it
ij=list(it.combinations_with_replacement(range(3),2))
loc=lambda a,b:ij.index(tuple(sorted((a,b))))
one={(loc(i,k),loc(k,j),3*i+j)for i,j,k in it.product(range(3),repeat=3)}
def bits(n):
 while n:
  k=n &-n
  yield k.bit_length()-1
  n-=k
def lift(rows,verb=False):
 eq={}
 v=0;pos={}
 for r,row in enumerate(rows):
  for j,a in enumerate(row):
   for k,h in enumerate(bits(a)):
    pos[r,j,h]=0
    if k or j==2:
     v+=1;pos[r,j,h]=1<<v
  for i,j,k in it.product(*map(bits,row)):
   eq.setdefault((i,j,k),[]).append(pos[r,0,i]^pos[r,1,j]^pos[r,2,k])
 basis={}
 if not one<=eq.keys():raise ValueError('missing')
 for co,vs in eq.items():
  if len(vs)%2!=int(co in one):raise ValueError(co)
  b=(len(vs)//2)%2
  for x in vs:b^=x
  while b:
   if b==1:return
   i=b.bit_length()-1
   if i not in basis:
    basis[i]=b;break
   b^=basis[i]
 free=[k for k in range(1,v+1) if k not in basis]
 if verb:print(v,len(basis),len(free))
 for guess in range(1<<len(free)):
  sol=1
  for k in bits(guess):sol|=1<<free[k]
  for k in sorted(basis):sol|=((sol&basis[k]).bit_count()%2)<<k
  if all(sum((-1)**((y&sol).bit_count()%2) for y in vs)==int(co in one) for co,vs in eq.items()):
   yield [[tuple(((-1 if pos[r,j,h]&sol else 1) if a>>h&1 else 0) for h in range(9 if j==2 else 6)) for r,a in enumerate(t)]for j,t in enumerate(zip(*rows))]
def readset():
 return [list(zip(*[iter(map(int,x.split()))]*3))for x in open('set')]
if __name__=='__main__':
 data=readset()
 for l in open('b44'):
  c,n,i,*_=map(int,l.split('|')[0].split())
  print(i,len(list(lift(data[i-1],True))))
