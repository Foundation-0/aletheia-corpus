def move(T,p,k,typ):
 # keys t: ambient polar, start remove last coord 
 mod=p**k
 B={((),a[:i]+a[i+1:],j):x%mod for a,x in T.items() if x%mod for i,j in enumerate(a)}
 rank=len(next(iter(T)))
 for l in range(rank-1):
  V={}
  for (done,t,z),c in B.items():
   for i,j in enumerate(t):
    if i and j==t[i-1]:continue
    rest=t[:i]+t[i+1:]
    for h in range(max(0,done[-1]-j) if done else 0,z+1):
     if rest and j+h>rest[0]+z-h:break
     if not rest and pow(typ,z-h,mod)==0:continue
     x=c*comb(j+h,h)*(-1)**h%mod
     if not x:continue
     slot=(done+(j+h,),rest,z-h)
     V[slot]=(V.get(slot,0)+x)%mod
  B={t:x for t,x in V.items() if x}
  if len(B)>10000:print('stage',l,len(B),flush=True)
 return {done+(z,):x*typ**z%mod for (done,_,z),x in B.items() if x*typ**z%mod}
