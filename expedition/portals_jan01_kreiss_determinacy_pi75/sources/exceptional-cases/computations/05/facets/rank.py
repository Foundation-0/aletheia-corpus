exec(open('m4solve.py').read().split('J=[')[0])
P=1000003
for k in range(2,1001):assert P%k
def check(Z):
 rank=0
 for j in range(15):
   I=np.flatnonzero(Z[rank:,j])
   if not len(I):continue
   t=rank+I[0];Z[[rank,t]]=Z[[t,rank]]
   s=pow(int(Z[rank,j]),-1,P)
   Z[rank]=(Z[rank]*s)%P
   if rank+1<len(Z):Z[rank+1:]=(Z[rank+1:]-Z[rank+1:,j,None]*Z[rank,None,:])%P
   rank+=1
   if rank==14:return True
 return False
assert np.all(np.gcd.reduce(H,axis=1)==1)
assert len(set(map(tuple,H)))==len(H)==36150
assert len(set(map(tuple,R)))==len(R)==21169
for i in range(0,len(H),100):
 B=H[i:i+100]@R.T
 assert B.min()>=0
 for b in B:
   F=R[b==0]
   if not check(F[:40].copy()):assert check(F.copy())
 if i%2000==0:print(i,flush=True)
print('all facets verified',len(H))
