import re,itertools as it
def parse(s,letter,n):
 v=[0]*n
 for sign,k in re.findall(r'([-+]?) *'+letter+r'(\d+)',s):v[int(k)-1]= -1 if sign=='-' else 1
 return v
p,w=[f.splitlines() for f in open('raw/ss').read().strip().split('\n\n')]
ab=[[parse(s,x,6) for s in p] for x in 'ab']
c=list(zip(*(parse(s.split('=')[1],'m',15) for s in w)))
abc=ab+[c]
def mask(a):return sum((x%2)<<i for i,x in enumerate(a))
def clos(t,n,extra=()):
 a=set([1<<i for i in range(n)]+list(extra))
 while True:
  d={x^y for x in a for y in a if x<y}
  if not d&t-a:return a,d-a
  a|=(d&t)
def cost(rows,depth=3):
 n=len(rows[0])
 t=set(map(mask,rows))
 c=len(t-{1<<i for i in range(n)})
 def find(ex,r):
  a,d=clos(t,n,ex)
  if t<=a:return True
  if not r:return False
  if r==1:d={x for x in d if any(u^x in a for u in t-a)}
  return any(find(ex+[x],r-1) for x in d if x not in ex)
 return c+next((i for i in range(depth+1) if find([],i)),depth+1)
def stats(abc):
 for x in abc:
  n=len(x[0]);t=set(map(mask,x));a,d=clos(t,n)
  print(list(map(mask,x)),sum(y.bit_count() for y in map(mask,x)),len(t),len(t-{1<<i for i in range(n)}),len(t-a))
if __name__=='__main__':
 stats(abc)
 print([cost(x) for x in abc])
def transpose(a):return list(zip(*a))
def mul(a,b):
 return [[sum(x*y for x,y in zip(u,v)) for v in transpose(b)]for u in a]
def ginv(p):
 z=[[p[(i+1)%3][(j+1)%3]*p[(i+2)%3][(j+2)%3]-p[(i+1)%3][(j+2)%3]*p[(i+2)%3][(j+1)%3] for j in range(3)]for i in range(3)]
 d=sum(x*y for x,y in zip(p[0],z[0]))
 if abs(d)==1:return [[d*x for x in r] for r in z]
ij=list(it.combinations_with_replacement(range(3),2));pairs=list(it.product(range(3),repeat=2))
def action(p,r,ab,order):
 return [[(p[i][k]*r[j][l]+(p[i][l]*r[j][k] if k!=l and order==ij else 0)) for k,l in order] for i,j in order]
def orbit(abc):
 for z in it.combinations(range(1,8),3):
  p=[[(x>>i)&1 for i in range(3)] for x in z]
  q=ginv(p)
  if not q:continue
  yield z,[mul(abc[0],action(p,p,0,ij)),mul(abc[1],action(q,q,0,ij)),mul(abc[2],action(q,p,0,pairs))]
def stats2(b):
 return sum(len(set(map(mask,x))-{1<<i for i in range(len(x[0]))}) for x in b)+6,sum(mask(r).bit_count() for x in b for r in x)
if __name__=='__main__':
 for z,b in orbit(abc):
  print(z,stats2(b),[cost(x,1) for x in b])
