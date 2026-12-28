from signed import *
def mininput(t):
 u={unit(6,i)for i in range(6)}
 target=set(map(norm,t))-u
 while True:
  fresh={norm(plus(a,b,e))for a,b in it.combinations(u,2)for e in [1,-1]}&target-u
  if not fresh:return len(target)+int(not target<=u)
  u.update(fresh)
cnt=Counter();total=0;keep={}
data=datafile('totalter')
for i,t in enumerate(data,1):
 l=100
 for s in lift(t):
  total+=1
  v=sum(mininput(y)for y in s[:2])
  l=min(l,v)
 w=len({c for a,b,c in t if c.bit_count()>1})+6
 cnt[l,w]+=1
 keep[i]=l
print(cnt,total)
for line in open('total47'):
 a,b,i,_,_,w=map(int,line.split('|')[0].split())
 if keep[i]+w<47:print(keep[i],w,line)
