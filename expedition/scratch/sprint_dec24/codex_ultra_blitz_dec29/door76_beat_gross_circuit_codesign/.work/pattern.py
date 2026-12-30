import itertools
def orders():
 for x in itertools.permutations(range(7),6):
  if not(x[0]<x[1]<x[2] and x[3]<x[4]<x[5]):continue
  for z in itertools.permutations(range(7),6):
   if not all(x[i]!=z[j] and x[j]!=z[i] and (x[i]<z[j])==(x[j]<z[i]) for i in range(3) for j in range(3,6)):continue
   if len(set(x+z))==7:yield x,z
if __name__=='__main__':
 import collections
 s=list(orders());print(len(s),len(s)*36,collections.Counter(''.join('A' if i in x[:3] else 'B' if i in x else '.' for i in range(7)) for x,z in s))
