from t9 import *
I,Y,d=load(sys.argv[1]); R=Run(I,float(sys.argv[2]),amp=.1,bmp=.3,smo=.12); R.mapk=.2; R.every=5; R.Y=Y; t=-math.log(-d)
import evo
for seg in range(12):
    s0,r0,m0=R.steps,R.rej,getattr(R,'nmap',0); R.go('l',t,t+.1); t=R.t; d=-math.exp(-t); I.rhs(d,R.Y)
    jac=-d*math.pi/I.w; sp=(I.N*np.exp(-R.Y[2])/I.Ts)*jac*2*I.n/1.8; i=sp.argmax()
    # stiffness: per field error of a trial step
    h=1/sp.max(); f=lambda t,Y:(math.exp(-t)*math.pi/I.w)*I.rhs(-math.exp(-t),Y)
    k1=f(t,R.Y);k2=f(t+h/2,R.Y+h/2*k1);k3=f(t+h/2,R.Y+h/2*k2);k4=f(t+h,R.Y+h*k3);Yi=R.Y+h/6*(k1+2*k2+2*k3+k4);k5=f(t+h,Yi)
    er=h/10*(k4-k5)/scales(I,Yi); e=np.sqrt(np.mean(er**2,axis=1))/R.tol
    x=diag(I,d,R.Y); print('t=%.2f d=%.2e steps %d rej %d maps %d R.h=%.1e 1/cfl=%.1e at i=%d'%(t,-d,R.steps-s0,R.rej-r0,getattr(R,'nmap',0)-m0,R.h,h,i),'e',' '.join('%s%.0e'%(k,v) for k,v in zip(FIELDS,e)),'argmax',abs(er).argmax()%I.n,'ham%.0e'%x['ham'],flush=True)
