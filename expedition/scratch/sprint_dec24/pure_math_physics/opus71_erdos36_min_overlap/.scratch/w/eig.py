from sdp import *
import sys
def excess(N,sol,pos):
    x=np.array(sol.x);X=np.zeros((N,N))
    for (i,j),k in pos.items():X[i,j]=X[j,i]=x[N+k]
    f=x[:N];return f,X-np.outer(f,f)
def rep(N,o,x):
    f,Z=excess(N,o[3],o[4]);h=2/N
    w,V=np.linalg.eigh(Z*h);print("val",round(o[0],6),"tr excess",round(w.sum(),5),"top",np.round(w[::-1][:8],5))
    for k in range(1,6):
        v=V[:,-k]/np.sqrt(h)
        co=[(m,round(h*(v*np.cos(np.pi*m*x)).sum(),2)) for m in range(1,16)];si=[(m,round(h*(v*np.sin(np.pi*m*x)).sum(),2)) for m in range(1,16)]
        print("  ev",round(w[-k],5),"even" if abs(v-v[::-1]).max()<1e-2 else "odd" if abs(v+v[::-1]).max()<1e-2 else "mix",[c for c in co if abs(c[1])>.25],[c for c in si if abs(c[1])>.25])
    print("  f",np.round(f[:N//2],2))
if __name__=="__main__":
    N=int(sys.argv[1]);x=(np.arange(N)+.5)/N*2-1;h=2/N;c=lambda m:h*np.cos(np.pi*m*x)
    b=[(c(1),.3871,.3873),(h*np.sin(np.pi*x),-1e-4,1e-4),(h*x,-1e-4,1e-4)]
    rep(N,run(N,diag=True,sym=True,boxes=b),x)
