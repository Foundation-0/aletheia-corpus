import sys,json
from opt4 import *
lim=min(vproj(g,t,TC)[2]*UM/g-DM/g for g,t in box);vv=vproj(8.8,.18,TC)
def check_enter(P,G,z0):
    """earliest time worst path enters {V<=1}, verifying saturation at the upper z-face of E for w in range"""
    for t,x in path(z0,.45):
        q=x[[0,1,3]]
        # z upper root of E at (w,x)
        r=[]
        for w in x[1:3]:
            a=P[0,0];b=P[0,1]*w+P[0,2]*x[3];c=P[1,1]*w*w+2*P[1,2]*w*x[3]+P[2,2]*x[3]**2-1;d=b*b-a*c
            if d<0: return None,'empty',t
            zz=(-b+d**.5)/a;r.append(zz)
            if G@np.array([zz,w,x[3]])<UM: return None,'unsat',t
        if x[0]<=min(r): return t,min(r),max(r)
    return None,'time',0
if sys.argv[1]=='E1':
    z0=float(sys.argv[2]);al,be=float(sys.argv[3]),float(sys.argv[4]);pa=path(z0,.3);best=None
    for vt in (.85,.7,.5,.3,.1):
        k=next((i for i,(t,x) in enumerate(pa) if vv@x[[0,1,3]]<vt*z0),None);t,x=pa[k];q=x[[0,1,3]]
        try:(P,H),f,c,_=solve(lambda P,H:np.log(q@P@q),[K],al,be,st(S,.7),ZW)
        except Exception as e: continue
        print('E1',z0,al,be,vt,'V',round(np.exp(f),3),'feas',round(c,6),check_enter(P,K,z0),json.dumps([P.tolist(),H.tolist()]))
else:
    P1=np.array(json.loads(open(sys.argv[2]).read())[0]);fr,al,be=map(float,sys.argv[3:6]);pa=path(fr*lim)
    A,_=plant(8.8,.18,TC);S2=solve_continuous_are(A+np.eye(3),B[:,None],np.eye(3)*1e-2,np.eye(1))
    for vt in (0,-.2,-.4):
        k=next(i for i,(t,x) in enumerate(pa) if vv@x[[0,1,3]]<vt*lim);t,x=pa[k];q=x[[0,1,3]]
        ex=lambda P:[.93-be/al*eigh(P1,P,eigvals_only=True)[-1]]
        try:(P,H),f,c,_=solve(lambda P,H:np.log(q@P@q),[],al,be,st(S2,.8),ZW*.985,ex)
        except Exception as e: continue
        for kap in (3,10): pass
        G=(B@P); G=G*UM/ (H@np.linalg.solve(P,H))**.5
        print('E2',round(fr*lim,5),al,be,vt,'t',round(t,3),'V',round(np.exp(f),3),'feas',round(c,6),'peak',round(x[0],3),json.dumps([P.tolist(),H.tolist()]))
