from hunt import *
import sys
def test(t,p,u,wit,side):
 k,c,f,m,_=data(t,p)
 g=f['ZX'[side]]
 from collections import defaultdict, Counter
 which=defaultdict(list)
 for i,q in enumerate(wit):
  for a,row in enumerate(g):
   for j,v in row:
    if j==q//p:
     which[(a,(q-sum(x*y for x,y in zip(v,u)))%p)].append((i,v))
 assert all(len(l)%2==0 for l in which.values())
 vec={0:[0]*m}
 diffs=set()
 for _ in range(len(wit)):
  for l in which.values():
   for i,v in l:
    if i not in vec:continue
    for j,w in l:
     y=[a-b+c for a,b,c in zip(vec[i],v,w)]
     if j in vec and vec[j]!=y:
      diffs.add(tuple(a-b for a,b in zip(vec[j],y)))
     else:vec[j]=y
 print('check degrees',Counter(map(len,which.values())), 'support',len(vec),'constraints',diffs)
 print([(wit[j]//p,r) for j,r in sorted(vec.items())])
if __name__=='__main__':
 for i,l in enumerate(Path(sys.argv[1]).read_text().splitlines()[1:]):
  test(int(sys.argv[2]),int(sys.argv[3]),list(map(int,sys.argv[4:])),list(map(int,l.split()[4:])),i)
