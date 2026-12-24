from basis import *
import sympy as sy
from sympy.polys.matrices import DomainMatrix as DM
from time import time
F=sy.Symbol('x')
def prob(f,d,cuts):
 S,act,x=master(f,float(d),cuts)
 A,E,b,h=mat(f,float(d),cuts)
 A=sy.Matrix(A.round().astype(int))
 M=sy.Matrix.vstack(sy.ones(1,len(cols)),sy.Matrix([E[1].round().astype(int)]),sy.Matrix(G.tolist())-2*F*sy.Matrix(L.tolist()),sy.Matrix([H[1].tolist()]),-A[act[1:],:])
 rhs=sy.Matrix([1,15*d,*[0]*35,180*F**2,*[-720*F*(1-d if k==0 else d if k==1 else 1) for k,s in [list(cuts)[i] for i in act[1:]]]])
 tight=np.where(x.lower.marginals<1e-8)[0]
 m=np.vstack((E,-np.array(A[act[1:],:],float)))
 add=next(j for j in tight if np.linalg.matrix_rank(m[:,[*S,j]])==42)
 T=list(map(int,S))+[int(add)]
 print(T,act)
 R=M[:,T]
 t=time()
 a=DM.from_Matrix(R)
 print(a.domain)
 def rat(A,b):
  B,D=DM.from_Matrix(A).unify(DM.from_Matrix(b))
  N,g=B.solve_den(D)
  return N.to_Matrix(),N.domain.to_sympy(g)
 num,den=rat(R,rhs)
 print('solved',time()-t, 'last',num[-1],'den',sy.factor(den))
 q=(num.T*A[0,T].T)[0]-den*720*F*(1-d)
 print(sy.factor(q))
 print('roots',sy.polys.polytools.intervals(q,eps=sy.Rational(1,10**14),inf=.065,sup=.066))
 y,z=rat(R.T,A[0,T].T)
 print('dual',time()-t,sy.factor(z))
 print('y1',sy.factor(y[0]))
 print('w',sy.factor(num[0]))
if __name__=='__main__':
 for f,d in [(.06588362527,Q(3197,10000)),(.06520563932,Q(5,16))]:
  prob(f,d,cuts1())
