from collections import Counter
from sys import argv
def solve(cap):
 C=[tuple(map(int,l.split()[1:])) for l in open('out210') if int(l.split()[0])<=cap]
 C.sort(key=lambda a:-sum(x.bit_count() for x in a))
 opts=[[i for i in range(115) if not x&i] for x in range(115)]
 print(len(C),flush=True)
 rows={}
 eq={}
 def elim(z):
  while z:
   k=z.bit_length()-1
   if k in eq:z^=eq[k]
   else:eq[k]=z;return
 for idx,t in enumerate(C):
  Z=1<<idx
  for i,e in enumerate(t):
   if not e or (i and t[i-1]==e):continue
   u=t[:i]+t[i+1:]
   out=[0]*7
   def rec(j,d):
    if j==7:
     if d==e:return
     # distinct target entries do not coalesce singly
     y=tuple(sorted(out))
     if len(set(y))<7:
      for x,q in Counter(y).items():
       if q==1:continue
       if sum(n.bit_count() for n in Counter(u[b] for b,r in enumerate(out) if r==x).values())!=q.bit_count():return
     rows[y]=rows.get(y,0)^Z
     return
    x=u[j]
    for v in opts[x]:
     if v>d:break
     if j and u[j-1]==x and x+v<out[j-1]:continue
     out[j]=x+v
     rec(j+1,d-v)
   rec(0,e)
  if idx%100==0:print(idx,len(rows),flush=True)
 for z in rows.values():elim(z)
 h=[a for i,a in enumerate(C) if i not in eq]
 print(len(h),h[:20])
if __name__=='__main__':solve(int(argv[1]))
