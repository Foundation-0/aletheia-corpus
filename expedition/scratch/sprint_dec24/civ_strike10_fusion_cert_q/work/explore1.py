import numpy as np
from scipy.linalg import solve_continuous_are, expm
def plant(g,tw,tc): return np.array([[g,g,0],[0,-1/tw,1/tw],[0,0,-1/tc]]), np.array([0,0,1.])
def vproj(g,tw,tc):
    a=g*tw/(1+g*tw); b=a/tw/(g+1/tc); return np.array([1,a,b])
def crit(A,B,K,um,hi,T=None):
    g=A[0,0]; h=0.02/g; T=T or 40/g
    def ok(z):
        x=np.array([z,0,0.]);n=int(T/h)
        f=lambda x:A@x-B*np.clip(K@x,-um,um)
        for i in range(n):
            k1=f(x);k2=f(x+h/2*k1);k3=f(x+h/2*k2);k4=f(x+h*k3);x=x+h/6*(k1+2*k2+2*k3+k4)
            if abs(x[0])>50*hi:return False
        return abs(x[0])<hi*1.0
    lo=0;h_=hi
    for _ in range(14):
        m=(lo+h_)/2
        if ok(m):lo=m
        else:h_=m
    return lo
if __name__=="__main__":
    for tc in (1.0,0.5):
      g,tw=8,.15
      A,B=plant(g,tw,tc);v=vproj(g,tw,tc);zs=v[2]/g
      print("tc",tc,"v",v,"z*/um",zs)
      for q in [(1,0,0),(100,0,0),(1e4,0,0),(1e4,0,1e2),(1e6,0,0),(1e4,1e4,0),(1e4,0,1e3),(1e3,0,1e3),(1e5,0,1e4)]:
        S=solve_continuous_are(A,B[:,None],np.diag(q)+1e-9*np.eye(3),np.eye(1));K=B@S
        c=crit(A,B,K,1.,zs*1.0)
        ev=np.linalg.eigvals(A-np.outer(B,K))
        print(q,"K",K.round(2),"ratio crit/z*",round(c/zs,3),"poles",ev.round(1))
