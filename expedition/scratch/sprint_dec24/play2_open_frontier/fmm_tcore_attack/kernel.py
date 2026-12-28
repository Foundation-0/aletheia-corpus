exec(open("lp.py").read())
for i in [1,2]:
 U=np.rollaxis(T,i);B=(X@U.reshape(8,64)).reshape(-1,8,8)%2
 b=np.array([rank(m) for m in B])
 for x in [1,3,10,12,107]:
  K=np.where((X@(M[x] if i==1 else M[x].T)%2).sum(1)==0)[0]; print(i,x,K,b[K],sum(b[K]))
