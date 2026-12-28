from lift import *
from collections import Counter
def mask(t):return sum(1<<i for i,x in enumerate(t)if x%2)
def unit(n,i):return tuple(int(j==i)for j in range(n))
def norm(a):return tuple(-x for x in a)if next((x for x in a if x),0)<0 else a
def plus(a,b,sgn):return tuple(x+sgn*y for x,y in zip(a,b))
def slp(t,mods):
 n=len(t[0]);units=[unit(n,i)for i in range(n)]
 need={mask(a):norm(a) for a in t}
 def rec(s,ops):
  if len(ops)==len(mods):return ops
  x=mods[len(ops)]
  for i,a in enumerate(s):
   for j,b in enumerate(s[:i]):
    if mask(a)^mask(b)!=x:continue
    for e in (1,-1):
     v=plus(a,b,e)
     if max(map(abs,v))>1:continue
     if x in need and norm(v)!=need[x]:continue
     res=rec(s+[v],ops+[(i+1,e*(j+1))])
     if res:return res
 return rec(units,[])
def datafile(fn):return [list(zip(*[iter(map(int,x.split()))]*3))for x in open(fn)]
def tryter():
 data=datafile('ter')
 z=Counter()
 for l in sorted(open('t47')):
  h,*g=[list(map(int,x.split()))for x in l.split('|')]
  c,n,i,*_=h
  if c>46:break
  for t in lift(data[i-1]):
   ops=[slp(ts,gs)for ts,gs in zip(t,g)]
   z[c,n,tuple(bool(y) for y in ops)]+=1
   if all(ops):
    print(l,t,ops);return
 print(z)
if __name__=='__main__':tryter()
