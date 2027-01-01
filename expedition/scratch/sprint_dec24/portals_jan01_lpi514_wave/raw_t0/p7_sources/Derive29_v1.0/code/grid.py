"""All observables on a grid of the step, for reading the step off every measured number."""
from low import *; import pickle
R=np.arange(9.3,10.301,.05); out=[]
for r in R:
    P=predict(float(r)); m=lowmass(P); f=lowforce(P); w=P['w']
    out.append(dict(r=float(r),inv=list(map(float,P['z']['inv'])),mv=list(map(float,P['m'])),yv=list(map(float,P['y'])),err=list(map(float,np.sqrt(np.diag(P['C'])))),low={k:float(v) for k,v in m.items()},force={k:float(v) for k,v in f.items()},V=list(map(float,P['V'])),p=list(map(float,P['p'])),w=list(map(float,w)),mbb=float(P['mbb']),mH=float(P['mH']),Mt=float(P['Mt']),rho=float(P['z']['rho']),L=P['L'],M=float(P['z']['M']),x=float(P['z']['x']),aUi=float(P['z']['aUi']),k=float(P['z']['k']),f=[float(P['z'][q]) for q in('f1','f2','f3')],yt=float(P['z']['yt'])))
pickle.dump(out,open('grid.pkl','wb')); print(len(out),'points')
