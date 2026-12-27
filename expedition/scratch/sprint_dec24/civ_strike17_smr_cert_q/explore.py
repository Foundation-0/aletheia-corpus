import sys,time; sys.path.insert(0,'deliverable')
from smr_engine import *
f=lambda x:round(float(x),3)
def show(name,p,hmax=600,end=200*3600):
    g=make_grid(end,hmax); t=time.time()
    U,L,e=safe_tube(p,p,g); n=len(U)-1
    r=fail_tube(p,p['eta'],g)
    print(name,'safe',f(Fraction(g[n],3600)),'steps',n,'ext',[f(x) for x in e],'fail',(f(Fraction(g[len(r[0])-1],3600)),r[1]) if r else None,'sec',round(time.time()-t,2))
    for h in (0,.1,1,5,10,20,30,40,50,60,70,80,100,120):
        k=next((i for i in range(n+1) if g[i]>=h*3600),None)
        if k is not None: print('   ',h,f(Fraction(U[k],NODE)),f(Fraction(U[k]-L[k],NODE)))
if __name__=='__main__':
    show('base',num(BASE)); show('upg',num(UPGRADE))
