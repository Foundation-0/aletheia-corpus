from lab import *
p,x=load('N2b_d35'); p.o['wpl']=0
r,J=p.residual(x); print(report('N2b',p,x,r@r,time.time())); print('links',p.links(x))
v=np.random.default_rng(0).normal(size=p.n); e=1e-6; a,b=p.residual(x+e*v,False),p.residual(x-e*v,False)
if len(a)==len(b)==len(r): print('jac err',abs((a-b)/2/e-J@v).max(),abs(J@v).max())
p,x=load('N1_d35_k3'); r,J=p.residual(x); print(report('N1',p,x,r@r,time.time())); t=time.time(); p.residual(x); print(time.time()-t); t=time.time(); p.links(x); print('links t',time.time()-t)
v=np.random.default_rng(0).normal(size=p.n); a,b=p.residual(x+e*v,False),p.residual(x-e*v,False)
if len(a)==len(b)==len(r): print('jac err',abs((a-b)/2/e-J@v).max(),abs(J@v).max())
