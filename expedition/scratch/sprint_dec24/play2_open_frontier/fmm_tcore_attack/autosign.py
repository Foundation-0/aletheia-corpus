import numpy as np,json
T=np.array(json.load(open('ref.json'))['T_core'])
def val(A):return np.einsum('ri,rj,rk->ijk',*A.transpose(1,0,2))
A=np.loadtxt('binary',dtype=int).reshape(-1,3,8)
X=np.arange(256)[:,None]>>np.arange(8)&1
gens=[]
for a,b,c in json.load(open('aut.json')):
 inv=X[np.argsort(X@X[a]%2@(1<<np.arange(8)))[1<<np.arange(8)]]
 gens.append(np.array([X[a].T,X[b].T,X[np.argsort(X@X[c]%2@(1<<np.arange(8)))[1<<np.arange(8)]]]))
def solve(A):
 B=(T-val(A))//2
 M=[]
 for i in np.where(A.ravel())[0]:
  a=A.copy();a.flat[i]+=1
  M.append(val(a)-val(A))
 M=np.array(M).reshape(len(M),-1).T%2
 N=np.c_[M,B.ravel()%2]
 t=0;ix=[]
 for j in range(len(N[0])-1):
  if not N[t:,j].any():continue
  u=N[t:,j].argmax()+t;N[[u,t]]=N[[t,u]]
  v=N[t].copy()
  N^=N[:,j,None]*v;N[t]=v
  ix.append(j);t+=1
 if N[t:,-1].any():return
 x=np.zeros(len(N[0])-1,int);x[ix]=N[:t,-1]
 F=A.copy();F[A!=0]-=2*x
 print('mod4',len(x)-t,abs(val(F)-T).sum())
 if np.array_equal(val(F),T):np.savetxt('ter17',F.reshape(-1,24),fmt='%d');quit()
seen={A.tobytes()};L=[A]
for i,B in enumerate(L):
 if i%100==0:print(i,len(L))
 solve(B)
 for g in gens:
  C=np.einsum('rmi,mij->rmj',B,g)%2
  if not np.array_equal((val(C)-T)%2,np.zeros_like(T)):raise ValueError
  if C.tobytes() not in seen:seen.add(C.tobytes());L.append(C)
