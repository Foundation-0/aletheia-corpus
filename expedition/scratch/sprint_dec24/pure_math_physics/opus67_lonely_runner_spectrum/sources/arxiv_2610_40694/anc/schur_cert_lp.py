# schur_cert_lp.py -- the linear program of Section 18 (after Corollary 18.7).
# Question: is there a real trigonometric polynomial Psi on T^n, invariant under the signed permutations of the
# coordinates, with frequencies |m_i| <= D, constant term 1, Psi <= 0 at every point of ((1/N)Z/Z)^n that has a
# coordinate with ||x_i|| <= d/N, and with nonnegative Fourier coefficients except on the vectors with one nonzero
# entry and on the vectors with two or three nonzero entries, all of them +-1 ?
# Such a polynomial would show ML > d/N for every set of n distinct positive integers without a, b, a+b.
# The answer "no solution" on the grid excludes every such polynomial of this degree.  Floating point (SciPy, HiGHS).
# usage: python3 schur_cert_lp.py n D N d        the paper uses   5 5 40 5   (no solution)   and   5 4 40 4   (solution)
import sys, itertools, numpy as np
from scipy.optimize import linprog
n=int(sys.argv[1]); D=int(sys.argv[2]); N=int(sys.argv[3]); dnum=int(sys.argv[4])
half=N//2
pts=np.array(list(itertools.combinations_with_replacement(range(half+1),n)))      # 0 <= x_1 <= ... <= x_n <= 1/2
bad=pts[pts.min(axis=1)<=dnum]
cosT=np.cos(2*np.pi*np.outer(np.arange(D+1),np.arange(half+1))/N)                # cosT[k][a] = cos(2 pi k a / N)
classes=[l for l in itertools.combinations_with_replacement(range(D+1),n) if any(l)]   # |m| up to order
def free(l):
    nz=[a for a in l if a]
    return len(nz)==1 or nz==[1,1] or nz==[1,1,1]
cols=[]
for l in classes:                                                                 # symmetrised product of cosines
    perms=set(itertools.permutations(l)); acc=np.zeros(len(bad))
    for p in perms:
        prod=np.ones(len(bad))
        for i,k in enumerate(p):
            if k: prod*=cosT[k][bad[:,i]]
        acc+=prod
    cols.append(acc/len(perms))
res=linprog(np.zeros(len(classes)),A_ub=np.array(cols).T,b_ub=-np.ones(len(bad)),
            bounds=[(None,None) if free(l) else (0,None) for l in classes],method='highs')
print('n=%d, degree %d, grid 1/%d, threshold %d/%d: %d coefficient classes, %d grid points: %s'
      %(n,D,N,dnum,N,len(classes),len(bad),'solution found' if res.status==0 else 'no solution'))
