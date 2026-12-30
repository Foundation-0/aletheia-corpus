from pathlib import Path
import json
import random
import networkx as nx
from math import dist

def route(doc):
 rows=doc['X']+doc['Z']
 n=max(max(r)for r in rows)+1
 edges=[(i,-1-q)for i,r in enumerate(rows)for q in r]
 rng=random.Random(n)
 for attempt in range(40):
    rng.shuffle(edges)
    g=[nx.Graph(),nx.Graph()]
    for u,v in edges:
        pref=rng.randrange(2)
        for k in sorted(range(2),key=lambda i:(g[i].number_of_edges(),((g[i].degree[u] if u in g[i] else 0)+(g[i].degree[v] if v in g[i] else 0)),pref^i)):
            g[k].add_edge(u,v)
            if nx.check_planarity(g[k])[0]:break
            g[k].remove_edge(u,v)
        else:break
    else:
        print('routed',attempt+1,[len(i.edges())for i in g],flush=True)
        doc['edges']=[[(r,-1-q) for r,q in edges if sub.has_edge(r,q)] for sub in g]
        return
    print('failed', attempt, [len(i.edges())for i in g],flush=True)
 raise ValueError("No decomposition found")
def grid(n):
 choices=sorted([(i+(j%2)*.5,j*0.866026) for i in range(-8,9) for j in range(-8,9)],
               key=lambda p: p[0]**2+p[1]**2)[:(n+1)//2]
 return (choices+choices)[:n]
if __name__=='__main__':
 import sys
 doc=json.loads(Path(sys.argv[1]).read_text())
 n=max(max(r)for r in doc['X']+doc['Z'])+1
 route(doc)
 doc['coordinates']=grid(n)
 print('diameter',max(dist(i,j) for i in doc['coordinates'] for j in doc['coordinates']))
 Path(sys.argv[2]).write_text(json.dumps(doc,indent=2)+'\n')
