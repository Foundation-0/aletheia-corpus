import itertools,math
def fit(X,Z,sites,max_dist=4):
 n=len(sites)
 far=[{j for j,c in enumerate(sites) if math.dist(c,u)>max_dist+1e-6} for u in sites]
 forbidden=[{q for row in X+Z if i in row for q in row} for i in range(n)]
 at={}
 def dfs(available):
  if not available:
   return [sites[j] for i,j in sorted((v,k) for k,v in at.items())]
  p=max((i for i in range(n) if i not in at),key=lambda i:(len(set(at)&far[i]),len(far[i])))
  valid=available.copy()
  for j in far[p]&set(at):
   valid-=forbidden[at[j]]
  if not at:valid&=set(range(6))
  for i in sorted(valid):
   at[p]=i
   out=dfs(available-{i})
   if out: return out
   del at[p]
 return dfs(set(range(n)))
if __name__=='__main__':
 import json
 c=json.load(open('21-9-3-b.json'))
 print(fit(c['X'],c['Z'],c['coordinates']))
def triangular(q):
 return (round(q[0]+q[1]/2,7),q[1]*math.sqrt(3)/2)
def sitesets():
 uv=list(itertools.product(range(-3,4), repeat=2))
 inner=[triangular(a) for a in uv if math.hypot(*triangular(a))<2.01]
 outer=[triangular(a) for a in uv if 2.5<math.hypot(*triangular(a))<2.65]
 for e in itertools.combinations(outer,2):
  yield inner+list(e)
if __name__=='__main__':
 for sites in sitesets():
  coords=fit(c['X'],c['Z'],sites)
  if coords:
   print(coords);break
