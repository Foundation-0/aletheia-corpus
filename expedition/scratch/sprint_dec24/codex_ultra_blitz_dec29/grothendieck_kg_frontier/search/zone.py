from gain import *
def coefs(n,s,P,H,k,th,h):
 e,A,B,C,b,c=params(n)
 delta=c+s*e**2-k+(b-s*e-k*th)**2/(2-s+k*th**2)
 return (4*e+s,2-2*s-P,-h,A+P*e-H,-(B+delta),C+e*delta-(1-e)*delta**2/(2*B))
def optzone(n,s,P,H,k,th,h=None):
 if h is None:h=prof(n,P,H,k,th,200)[0][0]
 r,p,v,a,b,t=coefs(n,s,P,H,k,th,h)
 X=np.linspace(0,.6,601)
 Z=np.clip(-(a+b*X)/(2*t),0,n*X)
 loss=(r*X+p)*X+v+(a+b*X+t*Z)*Z
 V=X[loss>=-s**2/(4/n+.29+s)]
 print([n,s,P,round(H,3),k,th],round(h,5),[round(x,4) for x in [min(V),max(V)]] if len(V) else '-','min Z when X small',round(max(0,(-a+np.sqrt(max(a*a-4*t*v,0)))/(2*t)),3))
if __name__=='__main__':
 for n in range(3,8):
    s=.05
    for P,H,k,th in [(1.8,.15,.6,.14),(1.85,.3,.5,.16),(1.8,.04,.56,.25),(1.7,0,.69,.35),(1.5,0,.65,.49),(1.3,0,.6,.55)]:
        optzone(n,s,P,H+1/n,k,th)
