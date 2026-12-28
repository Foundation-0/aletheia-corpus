import numpy as np,json
T=np.array(json.load(open('ref.json'))['T_core'])
def val(A):return np.einsum('ri,rj,rk->ijk',*A.transpose(1,0,2))
for f in ['ternary','binary']:
 A=np.loadtxt(f,dtype=int).reshape(-1,3,8)
 print(f,len(A),np.unique(T-val(A),return_counts=True))
def solve(A,k,tern):
 B=(T-val(A))//k
 M=[]
 for i in range(A.size):
  a=A.copy()
  a.flat[i]+=k
  M.append((val(a)-val(A))//k)
 M=np.array(M).reshape(A.size,-1).T%2
 if tern:M*=A.ravel()%2
 N=np.c_[M,B.ravel()%2]
 t=0;ix=[]
 for j in range(A.size):
  if not N[t:,j].any():continue
  u=N[t:,j].argmax()+t;N[[u,t]]=N[[t,u]]
  v=N[t].copy()
  N^=N[:,j,None]*v;N[t]=v
  ix.append(j);t+=1
 print(tern,t,N[t:,-1].sum())
 if N[t:,-1].any():return
 x=np.zeros(A.size,int);x[ix]=N[:t,-1]
 return A+k*x.reshape(A.shape)
for tern in [True,False]:
 B=solve(A,2,tern)
 if B is not None:
  B[B>1]-=4
  print(np.unique(T-val(B),return_counts=True));print(B)
  solve(B,4,False)
