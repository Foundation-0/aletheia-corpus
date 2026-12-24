from pathlib import Path
import highspy as H
import numpy as np,sys
base,n=map(int,Path('items.txt').read_text().splitlines()[0].split())
A=np.loadtxt('items.txt',skiprows=1,max_rows=n)
states=np.loadtxt('items.txt',skiprows=1+n,dtype=int)
M=np.loadtxt('constraints.txt',dtype=int,ndmin=2)
s,t,x,y,z=M.T
flex=sorted(set(s)|set(t)-{-1})
flex=[i for i in flex if i!=-1]
N=n+len(flex)
r=np.zeros(1001,dtype=np.int32)
r[flex]=np.arange(n,N)
B=np.stack((r[s],r[t],x,y,z),axis=1)
C=np.stack(((s!=-1),-(t!=-1).astype(int),np.ones(len(s)),(y!=x),(z!=y)),axis=1)
ok=C!=0
inds=B[ok].astype(np.int32)
coeff=C[ok]
rhs=(C>0).sum(axis=1)-1
start=ok.sum(axis=1).cumsum()-ok.sum(axis=1)
del B,C,ok
U=np.r_[np.ones(base),np.zeros(n-base),states[flex,1]]
obj=np.r_[-A[:,2],np.zeros(len(flex))]
hs=H.Highs()
hs.setOptionValue("threads",1)
hs.setOptionValue("time_limit",int(sys.argv[1]))
hs.setOptionValue("mip_abs_gap",0.01)
hs.setOptionValue("mip_rel_gap",0.)
hs.setOptionValue("mip_feasibility_tolerance",1e-8)
hs.setOptionValue("random_seed",42)
hs.addCols(N,obj,np.zeros(N),np.ones(N),0,[],[],[])
hs.changeColsIntegrality(N,np.arange(N),np.ones(N,dtype=np.uint8))
hs.addRows(len(s),np.full(len(s),-np.inf),rhs,len(inds),start,inds,coeff)
hs.changeObjectiveOffset(-obj@U)
if len(sys.argv)>2:
 I=np.where(A[:base,2]>int(sys.argv[2]))[0]
 hs.changeColsBounds(len(I),I,np.ones(len(I)),np.ones(len(I)))
hs.setSolution(N,np.arange(N),U)
hs.run()
print(hs.getModelStatus())
V=hs.getSolution().col_value
if len(V)!=N:exit()
for k in np.where(abs(U-V)>0.5)[0]:
 print(k,'-' if U[k] else '+',A[k] if k<n else flex[k-n])
def val(R):
 M=np.zeros((10,10))
 for i in range(n):
  if R[i]>.5:
   u,v=divmod(int(A[i,0]),10)
   M[u,v]+=1
 return max(np.linalg.eigvals(M).real)**(1/15)
print('gain',val(V)-val(U),'new',val(V))
with open(__import__("os").getenv("OUT", "sol.txt"),'w') as f:
 for i in range(n):
  if V[i]>.5:print(int(A[i,0]),int(A[i,1]),file=f)
