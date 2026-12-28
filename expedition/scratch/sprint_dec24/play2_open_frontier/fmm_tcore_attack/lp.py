from scout import *
from scipy.optimize import linprog,milp,LinearConstraint
T=np.array(json.load(open("ref.json"))["T_core"])
X=np.arange(256)[:,None]>>np.arange(8)&1
D=X@X.T%2
M=(X@T.reshape(8,-1)).reshape(-1,8,8)%2
r=np.array([rank(m) for m in M])
np.save('r',r)
