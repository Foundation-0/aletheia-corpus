import numpy as np, glob, math
from flint import nmod_mat
def read(file):
 with open(file) as f:
  n,r=map(int,f.readline().split())
  return np.array([list(map(int,line.split())) for line in f],dtype=np.int64).reshape(r,3,n)
def T(B):
 return np.einsum('si,sj,sk->ijk',*B.transpose(1,0,2)).ravel()
def jac(B):
 n=B.shape[2]; X=B.transpose(1,0,2); eye=np.eye(n,dtype=int)
 return np.stack([np.einsum('sa,sb,sc->sabc',*(v if i!=k else eye[j:j+1] for i,v in enumerate(X))) for k in range(3) for j in range(n)],axis=1).reshape(B.size,-1).T
def lift(A,B,p,pr=True):
 D=T(A)-T(B)
 if any(D%p):raise ValueError('wrong modulus')
 J=jac(B)
 for sparse in (True,False):
  M=J[:,B.ravel()!=0] if sparse else J
  if p==2:
   rows=np.packbits(np.hstack((M,D[:,None]//p))%2,axis=1,bitorder='little')
   piv={};ok=True
   for row in rows:
    v=int.from_bytes(row,'little')
    while v:
     i=v&-v
     if i not in piv:
      piv[i]=v
      break
     v^=piv[i]
   ok=1<<M.shape[1] not in piv
   r=len(piv)-int(not ok)
  else:
   r=nmod_mat((M%p).tolist(),p).rank()
   ok=r==nmod_mat((np.hstack((M,D[:,None]//p))%p).tolist(),p).rank()
  if pr: print('fixed support' if sparse else 'free',r, M.shape[1],ok)
  if ok:return sparse+1
 return 0

def select(M,p):
    R,r=nmod_mat((M%p).tolist(),p).rref()
    return np.array([next(j for j,x in enumerate(row) if x) for row in R.tolist()[:r]])

def recover(v,m):
    # Rational reconstruction with numerator and denominator bounded by floor(sqrt(m/2)).
    a,b,x,y=m,int(v)%m,0,1
    while 2*b*b>m:
        q=a//b
        a,b,x,y=b,a-q*b,y,x-q*y
    if 2*y*y<=m and math.gcd(y,m)==1:
        from fractions import Fraction
        return Fraction(b,y)
    return None

def hensel(A,B,p,h):
    # Freeze free variables and solve a nonsingular minor. Check ALL dependent rows.
    M=jac(B)
    sel=np.where(B.ravel()!=0)[0] if h==2 else np.arange(B.size)
    cols=sel[select(M[:,sel],p)]
    rows=select(M[:,cols].T,p)
    inv=np.array(nmod_mat((M[rows][:,cols]%p).tolist(),p).inv().tolist(),dtype=int)
    v=B.astype(object)
    def tensor(v):
        a,b,c=v.transpose(1,0,2)
        return (a[:,:,None,None]*b[:,None,:,None]*c[:,None,None,:]).sum(axis=0).ravel()
    target=T(A).astype(object)
    m=p
    for e in range(1,45):
        delta=target-tensor(v)
        if not any(delta):return ('integer',e,v.tolist())
        if any(delta%m):raise ValueError('not a lift')
        rhs=np.asarray((delta//m)%p,dtype=int)
        sol=inv@rhs[rows]%p
        if any((M[:,cols]@sol-rhs)%p):return ('branch blocked at',e+1)
        v.ravel()[cols]+=m*sol.astype(object)
        m*=p
        v=(v+m//2)%m-m//2
        if e%3==0:
            rat=np.array([recover(x,m) for x in v.ravel()],dtype=object)
            if all(x is not None for x in rat) and not any(tensor(rat.reshape(v.shape))-target):
                return ('rational',e+1,rat.reshape(v.shape).tolist())
    return ('unresolved at',45)

if __name__=='__main__':
    for path in sorted(glob.glob('m*.??')+glob.glob('bin/*.??')):
        direct=path[0]=='m'
        key=path[1:4] if direct else path[4:7]
        if not direct and not path.endswith({'O29':'27','F24':'23','Z22':'21'}[key]):continue
        if not path[-2:].isdigit():continue
        A,B=read(key+'0'),read(path)
        p=int(path[4]) if direct else 2
        if not direct:B%=2
        h=lift(A,B,p,direct)
        if direct or h:print(path,'support test',h,hensel(A,B,p,h) if h else 'no first lift',flush=True)
