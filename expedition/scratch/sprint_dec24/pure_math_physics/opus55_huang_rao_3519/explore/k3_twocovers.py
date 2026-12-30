from itertools import combinations
best=0;arg=None
N=9
trip=list(combinations(range(N),3))
for B1 in [(0,1,2)]:
  for B2 in trip:
    if not set(B1)&set(B2): continue
    for B3 in trip:
      if not (set(B3)&set(B1) and set(B3)&set(B2)): continue
      if set(B1)&set(B2)&set(B3): continue
      K=[p for p in combinations(range(N),2) if all(set(p)&set(B) for B in (B1,B2,B3))]
      if len(K)>best: best=len(K);arg=(B1,B2,B3,K)
print(best,arg)
