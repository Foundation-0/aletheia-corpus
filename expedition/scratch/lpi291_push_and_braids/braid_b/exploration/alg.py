from verify_braid_b_exact import *
m=Model()
cuts=[(0, (-1, 1, 1, 1)), (1, (-1, 1, 1, -1)), (0, (0, -1, 1, -1)), (2, (-1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, 1)), (2, (-1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1))]
bases=[[0, 37, 46, 47, 66, 99, 101, 122, 135, 136, 139, 150, 216, 226, 234, 251, 252, 259, 261, 268, 298, 313, 322, 323, 328, 339, 347, 355, 356, 363, 364, 386, 391, 395, 409, 410, 475, 482, 498, 534, 535,485],[0, 37, 46, 47, 66, 99, 101, 122, 136, 139, 150, 216, 226, 234, 251, 252, 261, 268, 298, 313, 322, 323, 328, 331, 339, 347, 355, 356, 363, 364, 386, 391, 395, 408, 410, 475, 481, 482, 498, 534, 535,311]]
for (d,f,lo,q),basis in zip(CASES,bases):
 p=proposal(m,d,cuts,basis)
 print('len',len(p[0]),p[0],residual(p[43],p[0]))
 print(prove(m,d,cuts,basis,p,lo,q)[0])
 den,*v=prove(m,d,cuts,basis,p,lo,q)[1]; wt={m.cols[j]:z[0]/den[0]/d.denominator for j,z in zip(basis,v)}
 ms=Counter()
 for (m0,s),w in wt.items():
  ms[m0]+=w
 L2=0;L3=0;dis=0
 for mask,w in ms.items():
  D=[sum(int(bool(BIT[i,j]&mask)) for j in V if j!=i) for i in V]
  L2+=sum(comb(t,2) for t in D)*w/60
  L3+=sum(comb(t,3) for t in D)*w/60
  dis+=(comb(mask.bit_count(),2)-sum(comb(t,2) for t in D))*w/45
 print('density',float(d*d),L2,L3,dis)
 print('masses',[(c,round(x,5)) for c,x in ms.items()])
