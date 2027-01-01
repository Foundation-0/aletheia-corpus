from itertools import permutations
from collections import Counter
def calc(L):
 n=len(L)
 A=[[row.index(j) for j in range(n)] for row in L]
 B=[[next(k for k in range(n) if L[k][i]==j) for j in range(n)] for i in range(n)]
 def fourth(M):
  W=[sum((M[i][l]==M[k][j])<<(k*n+l) for k in range(n) for l in range(n)) for i in range(n) for j in range(n)]
  return sum((u&v).bit_count()**2 for u in W for v in W)
 return [fourth(M) for M in (B,A,L)]
 c=0
def test(m):
 c=Counter()
 for p in permutations(range(m)):
  if p[0]:break
  L=[[m*(i^j)+(a+(p[b] if i else b)+i*j+j)%m for j in range(2) for b in range(m)] for i in range(2) for a in range(m)]
  r,b,s=calc(L)
  aff=all(p[i]==i*p[1]%m for i in range(m))
  assert r==s and r>=b and (not aff or r==b),(p,r,b,s,aff)
  if r==b and not aff and m%2: print('oops!',p)
  c[(r==b,aff)]+=1
 print(m,c)
for n in range(2,8):test(n)
