from verify_braid_b_exact import *
V16=range(16)
adj=[{i^t for t in (1,2,4,8,15)} for i in V16]
E=[(i,j) for i,j in combinations(V16,2) if j in adj[i]]
for k in (2,3,4):
 T={}
 for p in product(V16, repeat=k-1):
  r=(0,)+p
  h=sum(1<<i for i,(a,b) in enumerate(combinations(r,2)) if b in adj[a])
  tbl=T.setdefault(h,Counter())
  c=[sum(1<<i for i,v in enumerate(r) if v in a) for a in adj]
  for i,j in E:tbl[tuple(sorted((c[i],c[j])))]+=1
 for typ,tab in T.items():
  if typ!=min(sum(1<<i for i,(a,b) in enumerate(combinations(p,2)) if typ>>list(combinations(range(k),2)).index(tuple(sorted((a,b))))&1) for p in permutations(range(k))):continue
  cost,s,n=price(tab,2)
  print(k,typ,Q(cost*40,sum(tab.values())*2),s[:1<<k],n)
