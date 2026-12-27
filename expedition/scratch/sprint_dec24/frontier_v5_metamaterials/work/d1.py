from bloch import *
import sys,time, concurrent.futures as cf
rho=0.06
def line(m,o,w): return lambda f,k:1.0 if (k-o[f])%m==0 else w
des={'tri':(1,lambda f,k:1.0),'kag':(2,lambda f,k:1.0 if (k-(0,0,1)[f])%2==0 else 0.0)}
for w in (0.05,0.1,0.2,0.3,0.5): des['K2 w%.2f'%w]=(2,line(2,(0,0,1),w)); des['T2 w%.2f'%w]=(2,line(2,(0,0,0),w))
for w in (0.05,0.1,0.2,0.35): des['T3 w%.2f'%w]=(3,line(3,(0,0,0),w)); des['K3 w%.2f'%w]=(3,line(3,(0,0,1),w))
def ev(k):
    m,wt=des[k]; 
    if k=='kag': P,A,S=cell_lineweights(2,wt,lambda i,j:not(i%2==1 and j%2==1))
    else: P,A,S=cell_lineweights(m,wt)
    b=Bl(P,A,scale(P,A,S,rho)); C,_=b.homog(); Ex,Ey,nu,G,_=props(C); r=[b.buckle(s,6 if m<3 else 4)[0]/rho**3 for s in ((0,-1,0),(-1,0,0),(-1,-1,0),(0,0,1))]
    return k,Ex/hs(rho),Ey/hs(rho),nu,r
if __name__=='__main__':
    with cf.ProcessPoolExecutor(6) as ex:
        print('design       Ex/EHS Ey/EHS  nu   buckling stress/(E rho^3): uniax-y uniax-x biax shear | min')
        for k,a,b,nu,r in ex.map(ev,des): print('%-10s %.4f %.4f %.3f   '%(k,a,b,nu)+' '.join('%.4f'%x for x in r)+'  | %.4f'%min(r),flush=True)
