from geom import *
for rot in (False,True):
    D,W,H,lt=suite(0.15,8,10,rot)
    for r in (2.0,): D['spk%.1f'%r]=spoked(lt,W,H,1.0,r,rot,1 if rot else 0)
    for k,g in D.items():
        P=g['nodes'];print(rot,k,len(P),len(g['struts']),density(g),(abs(P[:,1])<1e-6).sum(),(abs(P[:,1]-H)<1e-6).sum(),P[:,1].max(),H)
