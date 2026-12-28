from itertools import combinations
def pal(n):
 if n==49:
  D={(x*x- y*y)%7+7*(2*x*y%7) for x in range(7) for y in range(7)}-{0}
  return [{(i%7+k%7)%7+7*((i//7+k//7)%7) for k in D} for i in range(n)]
 return [{(i+x*x)%n for x in range(1,n)}for i in range(n)]
for n in [29,37,41,49,53,61,73]:
 g=pal(n)
 print(n,[(k,max(len(set.intersection(*(g[i] for i in c))) for c in combinations(sorted(g[0]),k))) for k in [3,4,5]])
