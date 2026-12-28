import itertools as I
for n in range(30,43):
 for d in range(n//2+1,int(.61*n)+1):
  if n*d%2:continue
  types=[]
  for dist in I.combinations(range(2,(n+1)//2),d//2-1):
   S={1,n-1}|set(dist)|{n-x for x in dist}|({n//2}if d%2 else set())
   nbr={x:S&{(x+j)%n for j in S}for x in S}
   if max(map(len,nbr.values()))>n*10/37+.1:continue
   if any(nbr[x]&nbr[y]for x in S for y in nbr[x]):continue
   T=set(range(1,n))-S
   N=[{(x+j)%n for j in T}for x in range(n)]
   def clique(A,k):
    if k==1:return bool(A)
    if len(A)<k:return False
    return any(clique({z for z in N[y]&A if z>y},k-1)for y in sorted(A)[:len(A)-k+1])
   if clique(T,int(n*10/37+.1)):continue
   types.append(sorted(S))
  if types:print(n,d,len(types),types[0],flush=True)
