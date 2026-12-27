from par import *
mode,parent=sys.argv[1],sys.argv[2]
mat={'duct':(1.0,0.002,0.01,0.2,0.05,1),'low':(1.0,0.004,0.02,0.05,0.05,1)}[parent]
rho=0.15; jobs=[]
D,W,H,lt=suite(rho,8,10,False)
for r in (2.0,): D['spk%.1f'%r]=spoked(lt,W,H,1.0,r,False,0)
for k,g in D.items():
    g=norm(g,rho); gc=crack(g,W/2-1.55*lt,W/2+1.55*lt,H/2+0.13*lt)
    ctl=(0.4,1e-3,1e-2,5e-5,0.03,1e-9,3000)
    jobs.append((parent+' '+k,g,mode,mat,ctl,3,40)); jobs.append((parent+' '+k+' notch%d'%gc['ncut'],gc,mode,mat,ctl,3,40))
go(jobs,4)
