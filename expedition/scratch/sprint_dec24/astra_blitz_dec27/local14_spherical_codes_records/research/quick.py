exec(open('lp.py').read().split('for n in (16')[0])
# compute dual optima via row replacement (simplex)
for n in [16,32,64]:
 for s in [1,2,3,4,6,8,12,16]:
  A=[[U(u)[k] for u in X[:-1]]+[int(k==j)*(-1) for j in range(1,9)]+[n-1 if not k else -k-1] for k in range(9)]
  cost=[1/F(2-u)**s for u in X[:-1]]+[0]*8
  base=[7]+list(range(8,16))
  # dual simplex from cost-optimal? primal feasible all at .809? U negative. add artificial variables via standard artificials
  base=list(range(16,25))
  cost.extend([10**20]*9)
  for k,row in enumerate(A):
   row[-1:-1]=[int(k==j)*(1 if k==0 else -1) for j in range(9)]
   if k:A[k]=[-e for e in row]
  for _ in range(100):
   c=[cost[i]-sum(cost[j]*row[i] for j,row in zip(base,A)) for i in range(25)]
   i=min(range(25),key=lambda i:c[i])
   if c[i]>=0:break
   b=min((j for j,row in enumerate(A) if row[i]>0),key=lambda j:A[j][-1]/A[j][i])
   A[b]=[F(x,A[b][i]) for x in A[b]]
   base[b]=i
   for k,row in enumerate(A):
    if k!=b:A[k]=[x-row[i]*y for x,y in zip(row,A[b])]
  print(n,2*s,sh(sum(cost[i]*r[-1] for i,r in zip(base,A))*n/2),sorted(i for i in base if i<8),[i-7 for i in range(8,16) if i not in base],flush=True)
