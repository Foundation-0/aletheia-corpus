import zipfile,collections as c
def read(n,g=None):
 if g==None:g=zipfile.ZipFile('refs/g.zip').read(f'iter2DownXtra_150/n{n}.g6').splitlines()[0]
 s=''.join(format(a-63,'06b') for a in g[(4 if n>62 else 1):].strip())
 A=[set() for _ in range(n)]
 for i in range(n):
  for j in range(i):
   if s[i*(i-1)//2+j]=='1': A[i].add(j);A[j].add(i)
 return A
if __name__=='__main__':
 for n in [160,180,128,145,190]:
  A=read(n)
  print(n,c.Counter((len(b),sum(len(A[j]) for j in b)) for b in A).most_common(16))
  far=[set(range(n))-{i}-b-set.union(*(A[j] for j in b)) for i,b in enumerate(A)]
  print(c.Counter(len(far[i]&far[j]) for i in range(n) for j in range(i)))
  print(c.Counter(sum(len(A[k]&A[l]) for k in A[i]-{j} for l in A[j]-{i}) for i in range(n) for j in A[i] if j<i))
  if n==180:
   V=[i for i,b in enumerate(A) if len(b)==9]
   print('low',V)
   for i in V[:10]:print(i,A[i],sorted([j for j in V if j in far[i]]))
   print(c.Counter((len(A[i]),len(set(V)&b)) for i,b in enumerate(A)))
