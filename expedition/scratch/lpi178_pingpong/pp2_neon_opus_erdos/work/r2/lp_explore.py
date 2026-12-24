# exploratory (floats OK here; final certificate is checked exactly elsewhere)
import numpy as np
from scipy.optimize import linprog
xs = np.linspace(0, np.pi/2, 4001)
def best_upper(J):
    # vars: alpha, beta_1..J >=0 ; min alpha ; alpha - sum b_j cos(2jx) >= 2 sin x
    c = np.zeros(J+1); c[0] = 1
    A = []; b = []
    for x in xs:
        row = [-1] + [np.cos(2*j*x) for j in range(1, J+1)]
        A.append(row); b.append(-2*np.sin(x))
    res = linprog(c, A_ub=A, b_ub=b, bounds=[(None,None)]+[(0,None)]*J, method='highs')
    return res.x
def best_lower(J):
    # max gamma : gamma + sum d_j cos(2jx) <= sin x
    c = np.zeros(J+1); c[0] = -1
    A = []; b = []
    for x in xs:
        A.append([1] + [np.cos(2*j*x) for j in range(1, J+1)]); b.append(np.sin(x))
    res = linprog(c, A_ub=A, b_ub=b, bounds=[(None,None)]*(J+1), method='highs')
    return res.x
def passes(q, alpha, W0, gamma):
    m = q*(q-1)//2
    for eps in (0,1):
        s = q-eps
        L = (2-alpha)*s - 2*s*s/m + W0*s*s/(2*m)
        R2 = (4-4*gamma-4/m)*(s+4*(1-eps)-s*s/m)
        if not (L > 0 and L*L > R2): return False
    return True
for J in range(1, 7):
    up = best_upper(J); lo = best_lower(J)
    alpha = up[0]; W0 = alpha - up[1:].sum(); gamma = lo[0]
    qs = [q for q in range(4, 60) if q % 4 in (0,1) and not passes(q, alpha, W0, gamma)]
    print(J, "alpha=%.5f W0=%.4f gamma=%.5f" % (alpha, W0, gamma), "fails at", qs, "betas", np.round(up[1:],4), "deltas", np.round(lo[1:],4))
print("limits 4/pi=%.5f 2/pi=%.5f" % (4/np.pi, 2/np.pi))
