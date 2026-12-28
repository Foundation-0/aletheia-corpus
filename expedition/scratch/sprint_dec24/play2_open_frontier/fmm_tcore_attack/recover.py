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
M=[]
for i in range(A.size):
 a=A.copy();a.flat[i]+=1
 M.append(val(a)-val(A))
M=np.array(M).reshape(A.size,-1).T%2
N=np.c_[M,np.eye(512,dtype=int)]
ix=[]
for j in range(A.size):
 t=len(ix)
 if not N[t:,j].any():continue
 u=N[t:,j].argmax()+t;N[[u,t]]=N[[t,u]]
 v=N[t].copy()
 N^=N[:,j,None]*v;N[t]=v;ix.append(j)
W=N[:len(ix),A.size:];L=N[len(ix):,A.size:]
def canon(B,k):
 H=[]
 for row in B:
  x,y,z=row
  u,v=[int(a[np.where(a%2)[0][0]]) for a in [x,y]]
  H.append([x*pow(u,-1,k),y*pow(v,-1,k),z*u*v])
 return (np.array(H)+k//2)%k-k//2
def lift(B,k):
 q=((T-val(B))//k).ravel()%2
 if (L@q%2).any():return
 x=np.zeros(A.size,int);x[ix]=W@q%2
 return canon(B+x.reshape(A.shape)*k,k*2)
B=A.copy()
for i in range(1,13):
 B=lift(B,1<<i)
 if B is None:break
 print(i,np.unique(B,return_counts=True)[1].max(),sum(abs(B.ravel())<=2))
print(B)
