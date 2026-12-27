import sys,json
import opt4
from opt4 import *
nm,g,t,d=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]),abs(float(sys.argv[4]))
K=np.array([257.213,115.675,39.538]);opt4.K=K
opt4.DM=max(d,1e-5);opt4.box=[(g,t)];opt4.MAR=.05
# trajectory point objective: baseline oscillation points at critical start
from crit9 import sim
def traj(z0,h=1e-3):
    A=np.array([[g,g,0],[0,-1/t,1/t],[0,0,-1.]]);e=np.array([float(sys.argv[4]),0,0]);x=np.array([z0,0,0.]);o=[]
    f=lambda x:A@x+e-B*max(-UM,min(UM,K@x))
    for i in range(300):
        k1=f(x);x=x+h*f(x+h/2*k1);o.append(x.copy())
    return o
for al,be in ((.5,.1),(.5,.3),(1,.3)):
  for crit in [float(sys.argv[5])]:
    for w in (0,1):
        pts=traj(crit*.9)[::10]
        ob=(lambda P,H:np.log(P[0,0])) if w==0 else (lambda P,H:np.log(min(q@P@q for q in pts))+.5*np.log(P[0,0]))
        try:(P,H),f,c,_=opt4.solve(ob,[K],al,be,opt4.st(S,.7),.28)
        except Exception as e: print(e);continue
        r=P[0,0]**-.5;vals=[q@P@q for q in traj(crit*.97)]
        print(nm,al,be,w,'zaxis',round(r,5),round(r/crit,3),'feas',round(c,5),'first entry idx',next((i for i,v in enumerate(vals) if v<1),None),json.dumps([P.tolist(),H.tolist()]))
