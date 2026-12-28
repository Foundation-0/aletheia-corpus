import sympy as s,json,itertools,numpy as np
from fractions import Fraction as F
d=json.load(open('deliverable/data/q444.json'));q=json.load(open('../fmm_ternary_search/work/whypeel_TA_TB.json'))
A,B=[[s.Matrix([d[k][i] for i in q[L+'_indices']]) for k in 'UVW'] for L in 'AB']
for L in (A,B,[a.col_join(b) for a,b in zip(A,B)]):
 print('pairs',[s.Matrix([list(s.kronecker_product(x,y)) for x,y in zip(a.tolist() if False else [a.row(i) for i in range(a.rows)],[b.row(i) for i in range(b.rows)])]).rank() for a,b in itertools.combinations(L,2)])
 for a in L:
  idx=a.T.rref()[1];J=[i for i in range(a.rows) if i not in idx]
  print(idx,a[J,:].rank())
for i in range(3):
 r=json.load(open('ref.json'));t=np.array(r['T_core'])
 a=s.Matrix(np.moveaxis(t,i,0).reshape(8,64))
 ix=a.rref()[1];print(ix,a[:,ix].det())
 print('slice0',s.Matrix(np.moveaxis(t,i,0)[0]).rank())
