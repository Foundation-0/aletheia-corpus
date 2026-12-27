from par import *
rho=0.15; lt=2*S3/rho; W=6*lt; Hh=8*lt*S3/2; lk=S3/rho
G={'tri':triangular(lt,W,Hh,1.0),'kag':kagome(lk,W,Hh,1.0),'spk2':spoked(lt,W,Hh,0.75,1.5)}
ctl=(0.4,1e-3,5e-3,1e-5,0.05,1e-10,5000)
go([(k,g,'tension',MAT,ctl,ne,45) for k,g in G.items() for ne in (3,)])
