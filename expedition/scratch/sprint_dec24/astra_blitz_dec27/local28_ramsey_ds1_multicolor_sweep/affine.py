from itertools import combinations
def score(g,s):
 r=[sum(1<<x for x in row)for row in g]
 if s==3:return max((r[0]&r[i]&r[j]).bit_count()for i,j in combinations(range(1,len(r)),2))
 if s==4:return max((r[0]&r[i]&r[j]&r[k]).bit_count()for i,j,k in combinations(range(1,len(r)),3))
 return max((r[0]&r[i]&r[j]&r[k]&r[l]).bit_count()for i,j,k,l in combinations(range(1,len(r)),4))
for n in (7,):
 for a in combinations(range(3,8),1):
  D={x+7*((v*x)%7) for x in range(1,7)for v in [0,1,*a]}|{7*x for x in range(1,7)}
  g=[{(i%7+k%7)%7+7*((i//7+k//7)%7) for k in D} for i in range(49)]
  print(a,[score(g,s) for s in (3,4,5)],[score([set(range(49))-{i}-r for i,r in enumerate(g)],s) for s in (3,4,5)])
