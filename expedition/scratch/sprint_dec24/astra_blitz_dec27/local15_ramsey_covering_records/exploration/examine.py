import itertools as it
def graph(row,p,n):
 a=[set() for _ in range(n)]
 for ts in row:
  t=list(map(int,ts.split(',')))
  for j in range(p):
   tri=[x-x%p+(x+j)%p if x<n//p*p else x for x in t]
   for i,l in it.permutations(tri,2):a[i].add(l)
 return a
def report(a):
 n=len(a)
 c=[(i,j) for i,j in it.combinations(range(n),2) if j not in a[i] and not any(a[l]&a[j] for l in a[i])]
 print('available',len(c),c[:25])
 def dfs(V,k,R):
  if k==0:
   yield R;return
  while len(V)>=k:
   i=V.pop()
   yield from dfs(V-a[i],k-1,R|{i})
 bad=list(dfs(set(range(n)),12,set()))
 print('bad',len(bad),bad[:2])
 print([sum(i in b and j in b for b in bad) for i,j in c][:16])
if __name__=='__main__':
 for n,p in [(42,7),(44,11)]:
  for l in open('t'+str(n)):
   report(graph(l.split()[6:],p,n))
