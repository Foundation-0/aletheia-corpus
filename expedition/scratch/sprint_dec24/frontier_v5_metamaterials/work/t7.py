from par import *
# notched/unnotched tension; brittle parent. crack fixed physical length, worst case over several notch positions
grp=sys.argv[1]; rho=0.10; mat=(1.0,0.01,0.02,0.015,0.02,1)
lt=2*S3/rho; nx,ny=9,10; W=nx*lt; H=ny*lt*S3/2
lw=lambda m,o,w,div:lineweighted(lt/div,W,H,lambda f,k:1.0 if (k-o[f])%m==0 else w)
G={'a':{'tri':triangular(lt,W,H,1.0),'kag':kagome(lt/2,W,H,1.0),'hex':suite(rho,nx,ny)[0]['hex']},
   'b':{'K2 .2':lw(2,(0,0,1),.2,2),'K2 .4':lw(2,(0,0,1),.4,2)},
   'c':{'T2 .2':lw(2,(0,0,0),.2,2),'T2 .4':lw(2,(0,0,0),.4,2)},
   'd':{'T3c .2':lw(3,(0,0,0),.2,1),'T2c .3':lw(2,(0,0,0),.3,1),'K2c .3':lw(2,(0,0,1),.3,1)}}[grp]
ne=lambda L,t:max(2,int(round(L/(lt/3)))); jobs=[]; ctl=(0.4,5e-4,2e-3,1e-4,0.05,1e-8,400)
for k,g in G.items():
    g=norm(g,rho); jobs.append((k,g,'tension',mat,ctl,ne,45))
    for sh in (0.0,0.5): 
        gc=crack(g,W/2+(sh-1.5)*lt,W/2+(sh+1.5)*lt,H/2+0.11*lt); jobs.append((k+' notch@%.1f cut%d'%(sh,gc['ncut']),gc,'tension',mat,ctl,ne,45))
go(jobs,2)
