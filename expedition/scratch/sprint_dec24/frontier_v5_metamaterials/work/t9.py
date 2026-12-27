from par import *
import collections
pr,rho=sys.argv[1],0.15; th,a,tie,div=map(float,sys.argv[2:6])
mat={'duct':(1.0,0.002,0.01,0.2,0.02,1),'low':(1.0,0.004,0.02,0.05,0.02,1),'brit':(1.0,0.01,0.02,0.015,0.02,1)}[pr]
lt=2*S3/rho; nx,ny=5,6; W=nx*lt; H=ny*lt*S3/2; ne=lambda L,t:max(2,int(round(L/(lt/3)))); ctl=(0.4,1e-3,4e-3,1e-4,0.04,1e-8,1200)
g=lens(triangular(lt,W,H,1.0),th,a,tie); g=norm(g,rho); inp=solver_input(g,'tension',mat,ctl,ne)
r=subprocess.run(['nice','./solver'],input=inp,capture_output=True,text=True,timeout=50); L=r.stdout.splitlines()
print('returncode',r.returncode,r.stderr.strip()[:90]); bad=[l for l in L if l.startswith('H ') and len(l.split())!=11]; print('malformed H lines:',bad[:3],'last line:',L[-1][:80])
seq=[(float(l.split()[3]),g['kind'][int(l.split()[2])]) for l in L if l.startswith('B ')]; print('broken by kind',collections.Counter(k for _,k in seq)); 
h=np.array([[float(x) for x in l.split()[1:4]] for l in L if l.startswith('H ') and len(l.split())==11]); V=W*H
for x in np.linspace(0,h[-1,0],16): i=np.searchsorted(h[:,0],x); i=min(i,len(h)-1); print('  strain %.4f  stress/(sy rho) %.4f  broken %d  kinds so far %s'%(h[i,0],h[i,1]/V/mat[1]/rho,h[i,2],dict(collections.Counter(k for l,k in seq if l<=h[i,0]))))
