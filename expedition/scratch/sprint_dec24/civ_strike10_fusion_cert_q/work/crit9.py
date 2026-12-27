import numpy as np
from scipy.linalg import expm
K=np.array([257.213,115.675,39.538]);UM=1.5;TC=1
def sim(g,t,d,z0,h=2e-4,T=2.,full=False):
    A=np.array([[g,g,0],[0,-1/t,1/t],[0,0,-1/TC]]);B=np.array([0,0,1.]);e=np.array([d,0,0])
    f=lambda x:A@x+e-B*max(-UM,min(UM,K@x))
    x=np.array([z0,0,0.]);pk=0
    for i in range(int(T/h)):
        k1=f(x);k2=f(x+h/2*k1);k3=f(x+h/2*k2);k4=f(x+h*k3);x=x+h/6*(k1+2*k2+2*k3+k4);pk=max(pk,abs(x[0]))
        if abs(x[0])>.6:return 1,i*h,pk
        if i*h>.3 and np.abs(x).max()<.004+.0: return 0,i*h,pk
    return 0,T,pk
if __name__=="__main__":
  for nm,g,t,d in(('nom',8,.15,0),('adv',8.8,.18,.0075),('fav',7.2,.12,-.0075)):
      lo,hi=.015,.07
      for _ in range(17):
          m=(lo+hi)/2
          if sim(g,t,d,m)[0]:hi=m
          else:lo=m
      a=g*t/(1+g*t);b=a/t/(g+1);print(nm,'crit',lo,hi,'ceil',(b*UM-d)/g,'safe-.4%',sim(g,t,d,lo*.996),'esc',sim(g,t,d,lo*1.004))
  print(sim(8,.15,0,.0347))
