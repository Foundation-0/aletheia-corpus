from collections import Counter
import glob,json
def vals(a,p):
 x,y,z=[[q%p for q in row] for row in a[::p]]
 L={};pairs=[]
 for i,j in ((x,y),(y,z),(z,x)):
  d=[(k-l)%p for k,l in zip(i,j)]
  pairs.append(d)
 degree=[]
 for i in range(3):
  diffs=Counter((j-k)%p for j in pairs[i] for k in pairs[i] if j!=k)
  nextdiffs=Counter((j-k)%p for j in pairs[i-1] for k in pairs[i-1] if j!=k)
  degree.append([sum(v*(v-1) for v in diffs.values())//4,sum(v*nextdiffs[k] for k,v in diffs.items())//2])
 return degree,sum(sum(z) for z in degree),sum(1 for i,a in enumerate(pairs[0]) for j,b in enumerate(pairs[1]) for k,c in enumerate(pairs[2]) if (a+b+c)%p==0 and i!=j)
for f in glob.glob('work/*-*.json')+glob.glob('../local27*/deliverable/data/codes/4*1??*.json'):
 a=json.load(open(f));p=a['n']//8
 if len(a['checks']['X'])!=p*3:continue
 h=a['checks']
 if a['n']==584:h={s:[sorted(q%8*p+q//8 for q in r) for r in m] for s,m in h.items()}
 print(p,[vals(t,p) for t in h.values()])
