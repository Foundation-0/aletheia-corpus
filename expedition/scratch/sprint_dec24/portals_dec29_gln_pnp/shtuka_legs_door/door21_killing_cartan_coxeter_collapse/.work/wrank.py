from itertools import combinations
from sys import argv
def rank(cap):
 C=[tuple(map(int,l.split()[1:])) for l in open('out210') if int(l.split()[0])<=cap]
 C.sort(key=lambda a:(sum(x.bit_count() for x in a),len(set(a))))
 ix={a:1<<i for i,a in enumerate(C)}
 eq={}
 def elim(z):
  while z:
   k=z.bit_length()-1
   if k in eq:z^=eq[k]
   else:eq[k]=z;return
 def apply(u,v,rem):
  # u donor, v targets; all nonempty s; no move if pop <31 
  def recv(d,a,rem):
   if d==0:return ix.get(tuple(sorted(a+q)),0)
   r=d&-d
   z=0
   for j,x in enumerate(a):
    c=1+x.bit_count()-(x+r).bit_count()
    if c<=rem:
     a[j]+=r
     z^=recv(d-r,a,rem-c)
     a[j]-=r
   return z
  q=list(u)
  t=list(v)
  def give(i,d,rem):
   if i==len(u):
    if not d:return 0
    if len(t)==1:
     if t[0].bit_count()+d.bit_count()-(t[0]+d).bit_count()>rem:return 0
     return ix.get(tuple(sorted(q+[d+t[0]])),0)
    return recv(d,t,rem)
   z=give(i+1,d,rem)
   x=u[i]
   b=x
   while b:
    c=d.bit_count()+b.bit_count()-(d+b).bit_count()
    if c<=rem:
     q[i]=x-b
     z^=give(i+1,d+b,rem-c)
    b=(b-1)&x
   q[i]=x
   return z
  if len(v)==1:
   def hit(bb,rem,e,start):
    z=ix.get(tuple(sorted(q+[e])),0)
    for k in range(start,len(bb)):
     i,r=bb[k]
     c=e.bit_count()+1-(e+r).bit_count()
     if c<=rem:
      q[i]-=r
      z^=hit(bb,rem-c,e+r,k+1)
      q[i]+=r
    return z
   return hit([(i,r) for i,x in enumerate(u) for r in (1,2,4,8,16,32,64) if x&r],rem,v[0],0)^ix.get(tuple(sorted(q+t)),0)
  return give(0,0,rem)
 for pop in range(31,39):
  g=[a for a in C if sum(x.bit_count() for x in a)==pop]
  if not g:continue
  print(pop,len(g),flush=True)
  for a in g:
   for i in (7,6,5,4,3,2,1,0):
    if (a[i].bit_count()>=4 or pop==31):elim(apply(a[:i]+a[i+1:],(a[i],),pop-31))
  print(len(eq),flush=True)
  for a in g:
   for i,j,k in ((0,1,2),(0,1,3),(0,2,3),(1,2,3)):
    elim(apply((a[i],a[j],a[k]),tuple(x for l,x in enumerate(a) if l not in (i,j,k)),pop-31))
   if len(eq)>0 and len(eq)>len(C)-5:break
  h=[a for i,a in enumerate(C) if i not in eq and sum(x.bit_count() for x in a)<=pop]
  print(len(h),h[:2],flush=True)
  if pop==33:break
if __name__=='__main__':rank(int(argv[1]))
