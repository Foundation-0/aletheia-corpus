from par import *
rho=0.15; lt=2*S3/rho; W=5*lt; H=6*lt*S3/2; ne=lambda L,t:max(2,int(round(L/(lt/3))))
g=norm(lens(triangular(lt,W,H,1.0),22,5,0.4),rho); open('seg.txt','w').write(solver_input(g,'tension',(1.0,0.004,0.02,0.05,0.02,1),(0.4,1e-3,4e-3,1e-4,0.04,1e-8,1200),ne))
