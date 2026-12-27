import numpy as np
r=lambda f:np.array([[float(x) for x in l.split()[1:3]] for l in open(f) if l.startswith('H ')])
a,b=r('o1'),r('o2'); F=np.interp(a[:,0],b[:,0],b[:,1]); print(len(a),len(b),'max rel force diff (interp)',abs(a[:,1]-F).max()/a[:,1].max())
