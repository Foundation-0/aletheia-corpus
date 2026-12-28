from easy import *
def van(t,b,r):
 D=2*t+b;N=3**t*2**b
 V=[0]*(r+1)
 for i in range(r+1):V[(r+i-D)%(r+1)]=comb(t,i)*2**i*comb(b,r-i)
 U=sum(comb(t,i)*2**i*comb(b,j) for i in range(r+1) for j in range(r+1-i))
 m=(N+U-1)//U
 while True:
  E=m*U-N
  L=max(0,m*sum(V[1:])-E)
  S=[max(0,v*m-E) for v in V]
  if (D-r)*E>=max(L+sum((min(i,j)-1)*S[i] for i in range(1,r+1))-(j-1)*E for j in range(1,r+1)):return m
  m+=1
if __name__=='__main__':
 for (t,b,r),(lo,hi) in M.items():
  z,c=solve(3,t,b,r);v=van(t,b,r)
  if z>max(lo,v):print(t,b,r,lo,v,z,c[0])
  elif z>lo: print('skip',t,b,r,lo,v,z)
