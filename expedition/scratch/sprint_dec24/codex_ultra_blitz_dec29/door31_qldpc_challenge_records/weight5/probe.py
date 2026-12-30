from peel import *
def initial(a,side,i):
 x=a['checks'][side];z=a['checks']['Z' if side=='X' else 'X']
 renum=lambda rows:[[j-int(j>i)for j in r if j!=i]for r in rows]
 x1=renum(x);z1=renum([r for r in z if i not in r])
 return x1,z1
def low(x,z,n,d):
 return set().union(*(logicals(x,z,n,t) for t in range(1,d)))
def probe(a):
 n=a['n']-1;k=a['k']; d=a['distance']['d']
 for side in ['X','Z']:
  ctr=Counter()
  for i in range(n+1):
   x,z=initial(a,side,i)
   l=low(x,z,n,d)
   v=low(z,x,n,d)
   b=basis(x)
   h=len(basis([reduced(b,w) for w in l]))
   k1=n-len(b)-len(basis(z))
   z5=logicals(z,x,n,d)
   blockers=[sum(((w&s).bit_count()%2)<<j for j,w in enumerate(l)) for s in z5]
   block=any(p and p.bit_count()==len(l) for p in blockers)
   key=(k1,len(l),len(v),h,len(z5),block)
   if key not in ctr: print(i,side,key,flush=True)
   ctr[key]+=1
  print(len(ctr))
if __name__=='__main__':
 probe(json.loads((U/'77-14-5.json').read_text()))
