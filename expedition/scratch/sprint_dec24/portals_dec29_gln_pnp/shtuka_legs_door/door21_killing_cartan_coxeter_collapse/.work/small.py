from math import factorial,prod,comb
from collections import defaultdict,Counter
from ast import literal_eval
def v(x,p):
 if not x:return 9999
 a=0
 while x%p==0:a+=1;x//=p
 return a
def solve(A,d,p,cap):
 f=[v(factorial(i),p) for i in range(241)]
 m=len(next(iter(A)))
 M=defaultdict(list)
 for t,x in A.items():
  sh=tuple(sum(j//p**l%p for j in t[:d]) for l in range(7))
  M[(v(x,p)+sum(f[j] for j in t),sh,t[d:])].append((t[:d],x))
 lo=min(z[0] for z in M)
 print('lo',lo,'groups',len(M),flush=True)
 R=Counter()
 tot=0
 hits=0
 for i,(a,h,e) in enumerate(M):
  if a+lo>cap:continue
  for b,g,q in list(M)[i:]:
   if a+b>cap:continue
   same=(a,h,e)==(b,g,q)
   z=tuple(x+y for x,y in zip(e,q))
   lim=cap-a-b-sum(f[i] for i in z)+sum(f[i] for i in e+q)-int(p==2 and not same)
   if lim<0:continue
   c=0
   rem=lim
   for x,y in zip(h,g):
    c=max(0,(x+y+c-d*(p-1)+p-1)//p)
    rem-=c
   if rem<0:continue
   L=M[(a,h,e)]
   B=M[(b,g,q)]
   tot+=len(L)*len(B)
   for j,(u,w) in enumerate(L):
    for t,x in B[j if same else 0:]:
     ss=same and u==t
     bound=lim-int(p==2 and same and not ss)
     if bound<0:continue
     opts=[[(k,r+y,f[r+y]-f[r]-f[y]) for k,y in enumerate(t) if f[r+y]-f[r]-f[y]<=bound] for r in u]
     opts0=sorted(range(d),key=lambda j:len(opts[j]))
     if not opts[opts0[0]]:continue
     sg=(-1)**sum(x>y for i,y in enumerate(opts0) for x in opts0[:i])
     def visit(l,mask,vals,r,s):
      nonlocal hits
      if l==d:
       hits+=1
       R[tuple(sorted(vals))+z]+=s
       return
      for k,y,cost in opts[opts0[l]]:
       if mask>>k&1 or cost>r:continue
       n=vals.count(y)
       c=cost+f[n+1]-f[n]
       if c<=r:visit(l+1,mask|1<<k,vals+[y],r-c,-s if (mask>>k).bit_count()&1 else s)
     visit(0,0,[],bound,sg*w*x*(1+int(not ss)))
 print('attempts',tot,hits,len(R),flush=True)
 ans=Counter()
 keep={}
 for t,c in R.items():
  k=v(c,p)+sum(f[i] for i in t)+sum(f[j] for j in Counter(t[:d]).values())
  ans[k]+=1
  keep[k]=t
 print('min',sorted(ans.items())[:5],keep.get(min(ans,default=-1)),flush=True)
if __name__=='__main__':
 from sys import argv
 file,p,cap=argv[1:]
 A=literal_eval(open(file).read())
 solve(A,5 if file=='q6' else 7,int(p),int(cap))
