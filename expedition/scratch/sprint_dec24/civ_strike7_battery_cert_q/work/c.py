from scout import *
off=(60.,.2,308.15,.002); on=(60.,8.,308.15,.002); s0=[315.65,0,0,0,0]
def st(s,t,T,a):
    while t<T-1e-9:
        h=min(T-t,2.); s=step(s,h,*a); t+=h
    return s
base=st(s0,0,7400,off)
lo,hi=0,120
for _ in range(30):
    m=(lo+hi)/2; s=st(base,0,m,off); r,_,_=run(s,0,3e4,on)
    if r[0]>523: hi=m
    else: lo=m
a,b=0,120
for _ in range(30):
    m=(a+b)/2; s=st(base,0,m,off)
    if f(s,*on)[0]>0:b=m
    else:a=m
print("trap",7400+a,"crit",7400+lo,st(base,0,lo,off))
