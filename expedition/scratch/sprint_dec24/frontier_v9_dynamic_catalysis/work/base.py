from m2 import *
import m2
m0=m2.met
def met2(*a,**k):
    Jp,FE,eta,cap,Jh,P=m0(*a,**k); eta=np.where((eta>1)|(Jp<1e-9)|~np.isfinite(eta),-1,eta); return Jp,FE,eta,cap,Jh,P
m2.met=met2
def setN(k,al,de_,ah,dh):
    o=mk('N'); o.lk=np.log(np.array(k,float)); o.al,o.de,o.ah,o.dh=al,de_,ah,dh; return o
SETS={'a':([1e3,1e2,1e3,1e3,1e2],1.3,.6,.6,.1),'b':([1e3,1e2,1e3,1e2,1e2],1.3,.6,.6,.1),'c':([1e3,1e2,1e3,1e3,1e1],1.3,.6,.6,.1),'d':([1e4,1e2,1e3,1e3,1e2],1.2,.8,.7,.0)}
if __name__=='__main__':
    p=int(sys.argv[1]);t=time.time(); key='abcd'[p]; o=setN(*SETS[key])
    for eta in (.15,.3,.45,.6,.75):
        s,xs,d,xd=run(o,'TOF',0,20,2,par=eta,pop=200,it=450)
        print(key,eta,'STAT J %.3g FE %.3f eta %.3f |'%tuple(v[0] for v in s[:3]),'DYN J %.3g FE %.3f eta %.3f cap %.2g|'%tuple(v[0] for v in d[:4]),'x%.3g'%(d[0][0]/s[0][0]),np.round(xs,3),np.round(xd,3),'f=%.3g'%np.exp(-xd[-1]),flush=True)
    print(time.time()-t)
