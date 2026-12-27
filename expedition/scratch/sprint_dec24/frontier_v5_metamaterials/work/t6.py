from par import *
mode,rho,parent=sys.argv[1],float(sys.argv[2]),sys.argv[3]; sel=sys.argv[4].split(',') if len(sys.argv)>4 else None
mat={'duct':(1.0,0.002,0.01,0.2,0.02,1),'low':(1.0,0.004,0.02,0.05,0.02,1)}[parent]
D,W,H,lt=suite(rho,6,8,False)
for w in (0.2,0.4): D['BK%.2f'%w]=braced_kagome(lt/2,W,H,w)
D['BT2_0.3']=braced_tri(lt/2,W,H,0.3,2)
ne=lambda L,t:max(2,int(round(L/(lt/4)))); jobs=[]
for k,g in D.items():
    if sel and k not in sel: continue
    g=norm(g,rho); jobs.append((parent+' '+k,g,mode,mat,(0.4,1e-3,1e-2,1e-4,0.05,1e-8,800),ne,45))
go(jobs,4)
