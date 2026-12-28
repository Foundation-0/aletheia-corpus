from cuts import *
def rowscw(n,d,w,b):
 for k in range(1,w+1):
  if b*C(w,k)<C(n,k):break
  j=b*C(w,k)//C(n,k)
  yield k,[b*b*C(x,k)-(2*j+1)*C(w,k)*b+C(n,k)*j*(j+1) for x in [w,*range(w-d//2+1)]]
def lp(task,b):
 q,n,d,w=task
 if w:rr=cwlp(n,d,w);cc=list(rowscw(n,d,w,b))
 else:
  rr=qlp(n,d,q);cc=list(qcuts(n,d,q,b))
  if q==2:
   rr=[row[:1]+row[1::2] for row in rr];cc=[(i,row[:1]+row[1::2]) for i,row in cc]
 a=rr+[r for i,r in cc]
 v,u=solve(a)
 if v<b:
  return v,[(i if i<=len(rr) else -cc[i-len(rr)-1][0],x) for i,x in u]
def best(task,a,b):
 c=lp(task,b)
 if not c:return None
 while b>a:
  y=min(b-1,max(a,int(c[0])))
  t=lp(task,y)
  if not t:break
  c=t;b=y
 if y==a and t:raise ValueError
 while y+1<b:
  mid=(y+b)//2
  t=lp(task,mid)
  if not t:y=mid
  else:c=t;b=mid
 return b,c
if __name__=='__main__':
 recs={}
 for (q,n,d),(a,b) in sorted(qa.items()):
  if a==b:continue
  r=best((q,n,d,0),a,b)
  if r:print('q',q,n,d,b,r[0]-1,[i for i,x in r[1][1]],flush=True)
 for (n,d,w),(a,b) in sorted(cw.items(),key=lambda e:e[0][1:]):
  if (n,d,w) in excl or not b or a==b:continue
  r=best((2,n,d,w),a,b)
  if r:print('c',n,d,w,b,r[0]-1,[i for i,x in r[1][1]],flush=True)
