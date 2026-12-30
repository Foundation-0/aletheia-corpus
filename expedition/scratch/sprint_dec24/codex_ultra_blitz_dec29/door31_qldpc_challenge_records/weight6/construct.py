import json,random,networkx as nx
from mixed import checks,mixed
X,Z=checks([1,3,2,6,4,5])
H,G,p,q=mixed(X,Z)
schedule=[[[i,row[t]] for i,row in enumerate(H+G)] for t in range(6)]
def partition():
 rng=random.Random(678)
 for trial in range(10000):
  layers=[[],[]]
  for q in range(21):
   incident=[i for i,row in enumerate(H+G) if q in row]
   rng.shuffle(incident)
   for j,r in enumerate(incident):layers[j//2].append([r,q])
  if all(nx.check_planarity(nx.Graph([(r,14+q) for r,q in l]))[0] for l in layers):
   print('partition',trial);return layers
 raise ValueError('partition')
coords=[[x,y] for x in range(5) for y in range(5) if abs(x-2)+abs(y-2)<4]
edges=partition()
doc=dict(X=[sorted(r) for r in H],Z=[sorted(r) for r in G],schedule=schedule,edges=edges,coordinates=coords)
json.dump(doc,open('21-9-3-b.json','w'))
from packing import fit, sitesets
for sites in sitesets():
    compact=fit(doc['X'],doc['Z'],sites)
    if compact:
        doc['coordinates']=compact
        with open('21-9-3-b-single.json','w') as f:
            json.dump(doc,f)
        break
else:
    raise RuntimeError('No placement found')
