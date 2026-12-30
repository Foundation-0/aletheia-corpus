from local import *
import subprocess,itertools
def hscreen(rows):
 data=''.join(' '.join(map(str,r))+'\n' for r in rows)
 return list(map(float,subprocess.check_output(['./screen'],input=data.encode()).split()))
def gap(n,s,slack,pars,x0,z0,lo,hi):
 r,p,_,a,b,t=coefs(n,s,*pars,0)
 if t<=0:return -2
 xs=np.array([lo,hi]+([x0] if lo<x0<hi else []))
 z=np.maximum(np.where(xs<x0,z0,0),-(a+b*xs)/(2*t))
 gap=(r*xs+p)*xs+(a+b*xs+t*z)*z+slack
 # stationary when z constrained
 for z,low,high in ((z0,lo,min(hi,x0)),(0,max(lo,x0),hi)):
    if low<=high:
        xx=np.clip(-(p+b*z)/(2*r),low,high)
        gap=np.append(gap,(r*xx+p)*xx+(a+b*xx+t*z)*z+slack)
 return min(gap)
def scan(n,s,x0,z0,x1,split):
 m=locmax(n,s,x0,z0)
 print(n,s,x0,z0,x1,split,m)
 for lo,hi,S in [(0,split,[[1.74,1.78,1.82,1.86],[.08,.12,.16,.2],[.45,.6,.75,.9],[.0,.10,.18]]),(split,x1,[[1.48,1.52,1.56,1.6,1.64],[0,.03],[.6,.7,.8,.9],[.2,.3,.4,.5]])]:
    rows=[(n,p,h+1/n,k,th) for p,h,k,th in itertools.product(*S)]
    vals=hscreen(rows)
    best=sorted([(gap(n,s,m[0],r[1:],x0,z0,lo,hi)-v, r,v) for r,v in zip(rows,vals)],reverse=True)
    print(*best[:2])
if __name__=='__main__':
 for n in range(4,8):
    s=[.095,.086,.079,.074][n-4]
    scan(n,s,.19,.16,[.35,.40,.45,.5][n-4],.27)
