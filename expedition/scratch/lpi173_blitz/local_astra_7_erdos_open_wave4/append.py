from math import prod
cases=[(2310,30,3,5),(4830,598,2,23),(21318,68,2,17),(34510,68,2,17),(73370,115,5,23),(86710,460,5,23),(206074,114,2,19),(71677177,305509,23,37),(34207446,86,2,43)]
with open('Examples700.lean','a') as o:
 for n,k,p,q in cases:
  fs=[i for i in range(2,48) if n%i==0 and all(i%j for j in range(2,i))]
  if prod(fs)!=n:raise ValueError(n)
  a,b=[next(t for t in range(1,28) if w**t>n) for w in (p,q)]
  g=n//(p*q)
  print(f'theorem bound_{n} : f {n} ≤ {g} ∧ {g} < {n} / P {n} := by\n  exact certify {k} {p} {q} {a} {b} {fs} (by decide +kernel)\n',file=o)
 print('end Erdos700\n',file=o)
 for n,*_ in cases:print(f'#print axioms Erdos700.bound_{n}',file=o)
