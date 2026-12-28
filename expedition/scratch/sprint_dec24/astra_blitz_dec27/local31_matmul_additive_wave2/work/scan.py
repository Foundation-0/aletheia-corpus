from synth import *
def circuits(t):
 n=len(t[0])
 u=[unit(n,i)for i in range(n)]
 need=set(map(norm,t))-set(u)
 def close(a):
  left=need-set(a)
  while left:
   b=[t for t in sorted(left)if any(norm(plus(t,x,e))in a for x in a for e in [-1,1])]
   if not b:break
   a+=b;left.difference_update(b)
  return a
 a=close(u[:])
 if need<=set(a):return a[n:]
 for b,c in it.combinations(a,2):
  for e in [-1,1]:
   v=norm(plus(b,c,e))
   if v in a:continue
   z=close(a+[v])
   if need<=set(z):return z[n:]
def tryz():
 data=datafile('ter')
 l=Counter()
 for line in sorted(open('t47')):
  h,*g=[list(map(int,x.split()))for x in line.split('|')]
  c,n,i,*_=h
  if c>47:break
  for t in lift(data[i-1]):
   u,v=[circuits(ts) for ts in t[:2]]
   pair=(len(u)if u else 20)+(len(v)if v else 20)
   l[c,n,pair]+=1
   if pair+h[-1]>=48:continue
   a=slp(t[2],g[2])
   if a:
    print(c,n,i,len(u),len(v),pair+h[-1]);break
 print(l)
if __name__=='__main__':tryz()
