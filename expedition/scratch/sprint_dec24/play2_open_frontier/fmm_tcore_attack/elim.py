exec(open('distribution.py').read().split('for i in range(8):')[0])
for k in range(8):
 for _ in range(30):
  i,j=np.random.choice(4,2,False);G[i,0]^=G[j,0];G[j,1]^=G[i,1]
 E=np.einsum('ai,ij,ik->ajk',X[:16,:4],G[:,0],G[:,1])%2
 A=ranks((M[::2,None]^E).reshape(-1,8,8)).reshape(-1,16)
 b=A.min(1)
 L=b[:,None]+(b[:,None]^D[::2,::2])%2
 # if >= 12.01 prune all constraints by optimal dual
 live=set(range(128));cnt=0;ok=[]
 while live:
  c=min(live);l=linprog(np.ones(127),-D[2::2,2::2],-L[1:,c],options=dict(threads=1));cnt+=1
  if l.fun<12.00001:ok.append((c,round(l.fun,3)));live.remove(c)
  else:live={z for z in live if -l.ineqlin.marginals@L[1:,z]<=12.00001}
 print(cnt,len(ok),ok[:8])
