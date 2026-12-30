import sys,types,numpy as np; S=sys.argv[1]; t=open(S+'/interior_solver.py').read()
for name,o,n in (('good','',''),('EE for all','P[PAR[k]] @ Y[j]',"P['EE'] @ Y[j]"),('EE<->EO','P[PAR[k]] @ Y[j]',"P[dict(EE='EO',EO='EE',OO='OO')[PAR[k]]] @ Y[j]"),('left behind','P[PAR[k]] @ Y[j]','Y[j]')):
    m=types.ModuleType('m'); exec(t.replace(o,n) if o else t,m.__dict__)
    I=m.Interior(48,.5,.5,30.); R=m.Run(I,1e-8); g=lambda R,d:R.steps>3000
    with np.errstate(all='ignore'):
        ok=R.go('phase',0,.99) and R.go('phase',-.01,.3,g); x=I.measure(R.d,R.Y); print(name,ok,R.maps,'%.2e %.2e %.2e'%(x['ham'],x['mom'],I.area(R.Y)/183.156107-1),flush=True)
