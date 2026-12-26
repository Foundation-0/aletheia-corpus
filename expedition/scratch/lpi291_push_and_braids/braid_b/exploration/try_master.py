from basis import *
for d,f in [(.3197,28/425),(.3125,241/3696)]:
 cuts=cuts1()
 A,E,b,h=mat(f,d,cuts)
 fit=linprog([0]*len(idx)+[-1],A_ub=np.column_stack((-A,h/f)),b_ub=np.zeros(len(A)),A_eq=np.column_stack((E,np.zeros(len(E)))),b_eq=b)
 print(fit.fun,fit.slack,-fit.ineqlin.marginals)
 print(np.where(fit.x>1e-9)[0])
 print(np.where(fit.lower.marginals<1e-9)[0])
