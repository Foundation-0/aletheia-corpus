from collections import Counter
import itertools as it
def analyze(A):
 n=len(A)
 B=[{i for i,k in enumerate(r) if k=='3'} for r in A]
 print('degrees',Counter(map(len,B)), 'edges',sum(map(len,B))//2)
 print('black dom',Counter(len(B[i]&B[j]) for i in range(n) for j in range(i) if j in B[i]))
 print('add cost',Counter(sum(len(B[k]&B[i]&B[j]) for k in B[i]&B[j])//2 for i in range(n) for j in range(i) if j not in B[i]))
 t=set(range(n));parts=[]
 while t:
  i=min(t)
  p=[j for j in t if B[i]==B[j]]
  t-=set(p)
  parts.append(p)
 print(len(parts),sorted(list(map(len,parts))))
 for i,p in enumerate(parts):
  print(f"{', '.join(map(str,p)):13s}",''.join('x' if a[0] in B[p[0]] else '.' for a in parts))
def get(f):
 x=open(f).readlines()[-1].split()[-1]
 A=[['-']*36 for _ in range(36)]
 def r(i):return 3*(i//3)+(i+1)%3
 for i in range(36):
  for j in range(i):
   if A[i][j]=='-':
    a,b=i,j;c=int(x[0]);x=x[1:]
    for u in range(3):
     A[a][b]=A[b][a]=str(c)
     a,b=r(a),r(b)
     if c<3:c=(c+1)%3
 return A
def sat(A):
 n=len(A)
 B=[{i for i,k in enumerate(r) if k=='3'} for r in A]
 for i in range(n):
  for j in range(i):
   if j not in B[i] and all(not (B[k]&B[i]&B[j]) for k in B[i]&B[j]):
    B[i].add(j);B[j].add(i)
 analyze([['3' if j in B[i] else '-' for j in range(n)] for i in range(n)])
def tri(f):
 x=open(f).readlines()[-1].split()[-1]
 A=[['-']*36 for _ in range(36)]
 def r(i):return 3*(i//3)+(i+1)%3 if i<33 else i
 for i in range(36):
  for j in range(i):
   if A[i][j]=='-':
    a,b=i,j;c=int(x[0]);x=x[1:]
    for u in range(3 if j<33 else 1):
     A[a][b]=A[b][a]=str(c)
     a,b=r(a),r(b)
     if c<3:c=(c+1)%3
 return A
sat(tri('r2'))
