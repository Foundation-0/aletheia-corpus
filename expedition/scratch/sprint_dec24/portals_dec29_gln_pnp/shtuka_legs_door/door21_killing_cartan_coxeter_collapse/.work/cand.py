from collections import Counter,defaultdict
import sys
cap=int(sys.argv[1])
groups=Counter()
for line in open('t.txt'):
 v,*a,x=map(int,line.split())
 if v+103<=cap:groups[v,tuple(sum(x>>i&1 for x in a) for i in range(6))]+=1
print('groups',len(groups),flush=True)
def carry(h,c,b,pre=()):
 if not h:
  if c<=b:yield pre+(c,)
  return
 for n in range(max(0,(h[0]+c-7)//2),min(b,(h[0]+c)//2)+1):
  yield from carry(h[1:],n,b-n,pre+(h[0]+c-2*n,))
keep={}
for (v,h) in groups:
 for (w,j) in groups:
  if v+w>cap or v>w:continue
  for t in carry(tuple(x+y for x,y in zip(h,j)),0,cap-v-w):
   keep[t]=min(keep.get(t,999),v+w+sum(h)+sum(j)-sum(t))
print('keep',len(keep),flush=True)
def candidates(t,m,b,a=()):
 if not m:
  yield a
  return
 if not any(t):
  if m-m.bit_count()<=b:yield a+(0,)*m
  return
 # recurse on bit rows
 if not a:a=(0,)*m
 if not t:return
def gen(t,b,gr=((0,8),)):
 if not t:
  if sum(j-j.bit_count() for i,j in gr)<=b:yield gr
  return
 def rec(s,gs,pre):
  if not gs:
   if not s:yield from gen(t[:-1],b,pre)
   return
  (i,j),*rest=gs
  for z in range(max(0,s-sum(j for i,j in rest)),min(j,s)+1):
   yield from rec(s-z,rest,pre+(((2*i,j-z),) if j>z else ())+(((2*i+1,z),) if z else ()))
 yield from rec(t[-1],gr,())
out=Counter()
with open('out'+str(cap),'w') as f:
 for t,z in sorted(keep.items(),key=lambda k:k[1]):
  for gr in gen(t,cap-z):
   l=z+sum(j-j.bit_count() for i,j in gr)
   if any(i%2 and j%2 for i,j in gr):l+=1
   if l<=cap:out[l]+=1;print(l,*[i for i,j in gr for k in range(j)],file=f)
print(out)
