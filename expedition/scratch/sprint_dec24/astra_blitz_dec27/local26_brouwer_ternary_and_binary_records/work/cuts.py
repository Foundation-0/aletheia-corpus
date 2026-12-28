from small import *
def cuts(n,d,w,b):
 # all coordinate patterns
 for k in range(1,min(8,w)+1):
  for l in range(0,k+1):
   s=C(w,l)*C(n-w,k-l)
   N=C(n,k)*C(k,l)
   j=b*s//N
   if not j: continue
   yield (k,l),[b*b*C(x,l)*C(n-2*w+x,k-l)-(2*j+1)*s*b+N*j*(j+1) for x in [w,*range(w-d//2+1)]]
def qcuts(n,d,q,b):
 for k in range(1,n):
  j=b//q**k
  if j:yield k,[b*b*C(n-x,k)-(2*j+1)*C(n,k)*b+C(n,k)*q**k*j*(j+1) for x in [0,*range(d,n+1)]]
def ok(rr,cc,b):
 # inequalities for chosen size b; transform constraint into affine lower bound b*Cx -rhs >=0 summed over entries, use RHS multiplied by 1/b times total b. 
 rows=rr+[r for i,r in cc]
 v,u=solve(rows)
 if v<b:return v,[(i if i<=len(rr) else cc[i-len(rr)-1][0],str(x)) for i,x in u]
if __name__=='__main__':
 for (n,d,w),(a,b) in sorted(cw.items(),key=lambda e:e[0][1:]):
  if (n,d,w) in excl or not b or a==b:continue
  rr=cwlp(n,d,w);cc=list(cuts(n,d,w,b))
  t=ok(rr,cc,b)
  if t:print('cw',n,d,w,b,t,flush=True)
 for (q,n,d),(a,b) in sorted(qa.items()):
  if a==b:continue
  t=ok(qlp(n,d,q),list(qcuts(n,d,q,b)),b)
  if t:print('q',q,n,d,b,t,flush=True)
