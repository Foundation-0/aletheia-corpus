from base import *
from ctypes import CDLL,c_uint64,c_uint
from itertools import combinations
lib=CDLL('./logicals.so')
def mask(v):return sum(1<<i for i in v)
def bits(v):
 while v:
  w=v&-v
  yield w.bit_length()-1
  v^=w
def exact(opp,n,d):
 if n>128 or d>7:raise ValueError((n,d))
 a=(c_uint64*(2*len(opp)))(*(w for v in opp for w in (v,v>>64)))
 cap=50000;out=(c_uint*(7*cap))()
 count=lib.find_alls(n,d,a,len(opp),out,cap)
 if count>=cap:raise ValueError('too many')
 candidates={mask(j for j in out[i:i+7] if j<n) for i in range(0,count*7,7)}
 return sorted((v for v in candidates if v.bit_count()<=d and all(not((v&r).bit_count()&1) for r in opp)),key=lambda x:(x.bit_count(),x))
def red(b,x):
 for p,r in b:
  if p&x:x^=r
 return x
def extend(b,x):
 r=red(b,x)
 if r:
  b.append((r&-r,r))
  return True
def basis(rows):
 b=[]
 for r in rows:extend(b,r)
 return b
def thin(rows):
 b=[]
 return [r for r in rows if extend(b,r)]
def exact_log(own,opp,n,d):
 b=basis(own)
 return [r for r in exact(opp,n,d) if red(b,r)]
def solve(small,long,own,other,budget,max_calls=10000):
 # Small residual own-side logicals must all be detected by a newly promoted opposite-side check or included in own-side checks.
 b=basis(own)
 individual={red(b,v):v for v in reversed(small)}
 reduced=list(individual)
 if not reduced:return [],[]
 patterns={}
 for l in long:
  m=sum(((v&l).bit_count()&1)<<i for i,v in enumerate(reduced))
  if m and m not in patterns:patterns[m]=l
 cover=sorted(patterns,key=int.bit_count,reverse=True)
 stack=0
 def search(needed,remaining,first):
  nonlocal stack
  stack+=1
  if not needed:return [],[]
  if not remaining or stack>max_calls:return
  forced=[];e=[]
  for i in bits(needed):
   if extend(e,reduced[i]):
    forced.append(individual[reduced[i]])
    if len(forced)>remaining:break
  if len(forced)<=remaining:return forced,[]
  if remaining==1:
   for m in cover[first:]:
    if (needed&m)==needed:return [],[patterns[m]]
   return
  for i in range(first,len(cover)):
   m=cover[i]
   if m&needed:
    got=search(needed&~m,remaining-1,i+1)
    if got:return got[0],got[1]+[patterns[m]]
    if stack>max_calls:return
 return search((1<<len(reduced))-1,budget,0)
def trial(rows,other,n,d,w,target,lim=2500):
 x,z=list(rows),list(other)
 zlow=exact_log(z,x,n,d-1)
 if zlow:
  z=thin(z+zlow)
 k=n-len(x)-len(z)
 if k<target:return
 xlow=exact_log(x,z,n,d-1)
 if not xlow:return x,z,k
 if k<=target:return
 zs=exact_log(z,x,n,w)
 for budget in range(1,k-target+1):
  p=solve(xlow,zs,x,z,budget,lim)
  if p:
   xx,zz=p;return x+xx,z+zz,k-len(xx)-len(zz)
def load(slug):
 p=(Path('../official')/'codes'/(slug+'.json'))
 if not p.exists():p=(u/'codes'/(slug+'.json'))
 if not p.exists():p=w/'pr_staging'/'codes'/(slug+'.json')
 a=json.loads(p.read_text())
 return tuple([mask(v) for v in a['checks'][s]] for s in 'XZ')
def puncture(side,opp,i):
 m=(1<<i)-1
 ren=lambda row:(row&m)|((row>>(i+1))<<i)
 return thin([ren(r) for r in side]),thin([ren(r) for r in opp if not ((r>>i)&1)])
def doc(x,z):
 return {'X':[list(bits(r))for r in x],'Z':[list(bits(r))for r in z]}
def pack(n,d,w,l=2):
 best=[0]*(n+1)
 for r in board:
  if r['w']>w or r['d']<d or r['l']>l:continue
  for i in range(r['n'],n+1):best[i]=max(best[i],best[i-r['n']]+r['k'])
 return max(best)
def scan(slug,d=None,wt=None,l=2,tot=5000,cap=999,goal=None):
 rec=next(r for r in board if r['slug']==slug)
 n=rec['n']-1
 if d is None:d=rec['d']
 if wt is None:wt=rec['w']
 target=goal or pack(n,d,wt,l)+1
 if target>rec['k']:return
 x,z=load(slug)
 print('scan',slug,n,target,d,wt,l,flush=True)
 cnt=0
 for label,a,b in [('X',x,z),('Z',z,x)]:
  for i in range(n+1):
   aa,bb=puncture(a,b,i)
   ans=trial(aa,bb,n,d,wt,target,tot)
   if ans:
    xx,zz,k=ans
    k1=n-len(aa)-len(bb)
    xxadd=xx[len(aa):];zzadd=zz[len(bb):]
    if label=='Z':xx,zz=zz,xx
    col=max(sum(r>>j&1 for r in xx+zz) for j in range(n))
    out=f'{n}-{k}-{d}-w{wt}-from-{slug}-{label}{i}'
    Path(out+'.json').write_text(json.dumps(doc(xx,zz)))
    print('hit',out,'col',col,'intermediate',k1,doc(xxadd,zzadd),flush=True)
    cnt+=1
    if cnt>=cap:return
if __name__=='__main__':
 for slug in '30-4-5 36-4-6 36-6-6-c 40-10-5-b 38-8-5 48-6-5 56-8-5 64-10-5 56-10-6 48-8-6-b 60-12-6-b 48-12-5 56-14-5 64-16-5 70-14-6 72-18-5 80-17-6 80-20-5-b 88-22-5'.split():
  try:scan(slug,cap=3)
  except FileNotFoundError as e:print(e)
