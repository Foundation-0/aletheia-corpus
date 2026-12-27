from par import *
mode,parent=sys.argv[1],sys.argv[2]
mat={'duct':(1.0,0.002,0.01,0.2,0.05,1),'low':(1.0,0.004,0.02,0.05,0.05,1)}[parent]
rho=0.15; jobs=[]
D,W,H,lt=suite(rho,8,10,False); D={k:D[k] for k in ('tri','kag')}
for w in (0.15,0.3,0.5): D['BK%.2f'%w]=braced_kagome(lt/2,W,H,w)
D['BT2_0.3']=braced_tri(lt/2,W,H,0.3,2); D['BT3_0.2']=braced_tri(lt/2,W,H,0.2,3); 
for k,g in D.items():
    g=norm(g,rho); gc=crack(g,W/2-1.55*lt,W/2+1.55*lt,H/2+0.13*lt)
    ctl=(0.4,1e-3,1e-2,5e-5,0.05,1e-9,1500)
    jobs.append((parent+' '+k,g,mode,mat,ctl,3,40)); jobs.append((parent+' '+k+' notch%d'%gc['ncut'],gc,mode,mat,ctl,3,40))
go(jobs,4)
