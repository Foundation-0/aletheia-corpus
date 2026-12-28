exec(open('distribution.py').read().split('for i in range(8):')[0])
for k in range(5):
 for _ in range(30):
  i,j=np.random.choice(4,2,False);G[i,0]^=G[j,0];G[j,1]^=G[i,1]
 for j in (1,2):
  Y=(X@np.rollaxis(T,j).reshape(8,64)).reshape(-1,8,8)%2
  d=X@G[:,j-1].T%2
  b=np.array([rank(np.vstack([m,G[np.where(a)[0],2-j]]))-sum(a) for a,m in zip(d,Y)])
  l=linprog(np.ones(255),-D[1:,1:],-b[1:],options=dict(threads=1))
  print(l.fun,Counter(b),min((b[:,None]+(b[:,None]^D)%2).sum(0)))
