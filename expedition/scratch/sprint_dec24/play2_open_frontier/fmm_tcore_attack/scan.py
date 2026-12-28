exec(open("autosign.py").read().split('seen=')[0].replace("A=np.loadtxt('binary',dtype=int).reshape(-1,3,8)",""))
import glob
def quick(A):
 b=(T-val(A))//2%2
 B={}
 for i in range(len(A)):
  for j in range(3):
   x,y,z=A[i,j],A[i,(j+1)%3],A[i,(j+2)%3]
   L=np.outer(y,z)
   for u in np.where(x)[0]:
    w=np.zeros_like(T);w[u]=L
    d=int.from_bytes(np.packbits(w.transpose(np.roll([0,1,2],j))).tobytes(),'little')
    while d and d.bit_length() in B:d^=B[d.bit_length()]
    if d:B[d.bit_length()]=d
 d=int.from_bytes(np.packbits(b).tobytes(),'little')
 while d and d.bit_length() in B:d^=B[d.bit_length()]
 return d==0
for f in ['binary']+glob.glob('tries/b*'):
 A=np.loadtxt(f,dtype=int).reshape(-1,3,8)
 if len(A)!=17 or f=='binary' or int(f.split('b')[-1])<=16:continue
 seen={A.tobytes()};L=[A]
 print(f)
 for i,B in enumerate(L):
  if quick(B):solve(B)
  for g in gens:
   C=np.einsum('rmi,mij->rmj',B,g)%2
   if C.tobytes() not in seen:seen.add(C.tobytes());L.append(C)
