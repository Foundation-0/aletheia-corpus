from search import *
def screened(slug,d=7,wt=7,cap=2,lim=3000):
 n,k0=map(int,slug.split('-')[:2]);n-=1
 target=pack(n,d,wt)+1
 print('scan',slug,n,target,d,wt,flush=True)
 if target>k0:return
 x,z=load(slug)
 cnt=0
 for label,a,b in [('X',x,z),('Z',z,x)]:
  # On the opposite side all codewords of weight <=7 are just parent codewords avoiding the puncture.
  bwords=exact(a,n+1,wt)
  for i in range(n+1):
   aa,bb=puncture(a,b,i)
   ren=lambda v:(v&((1<<i)-1)) | ((v>>(i+1))<<i)
   bchild=[ren(v) for v in bwords if not (v>>i&1)]
   bb=thin(bb+[v for v in bchild if v.bit_count()<d])
   k=n-len(aa)-len(bb)
   if k<target:continue
   xlow=exact_log(aa,bb,n,d-1)
   if xlow and k==target:continue
   bs=basis(bb)
   zs=[v for v in bchild if red(bs,v)]
   for budget in range(0,k-target+1):
    p=solve(xlow,zs,aa,bb,budget,lim)
    if p:
     xx,zz=p
     lc=aa+xx;rc=bb+zz
     kval=n-len(lc)-len(rc)
     if label=='Z':lc,rc=rc,lc
     col=max(sum(r>>j&1 for r in lc+rc) for j in range(n))
     out=f'{n}-{kval}-{d}-w{wt}-from-{slug}-{label}{i}'
     Path(out+'.json').write_text(json.dumps(doc(lc,rc)))
     print('hit',out,'col',col,'intermediate',k,doc(xx,zz),flush=True)
     cnt+=1
     if cnt>=cap:return
     break
if __name__=='__main__':
 for slug in '42-6-7 54-8-7 56-12-7 70-14-7-b 80-20-7 88-22-7'.split():screened(slug,lim=1200)
