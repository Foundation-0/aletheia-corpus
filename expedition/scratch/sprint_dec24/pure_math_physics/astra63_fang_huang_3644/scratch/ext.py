import json
import networkx as nx
from itertools import combinations
from math import factorial
w=json.load(open('witnesses.json'))
N=dict(E=nx.path_graph(2),A=nx.path_graph(3),B=nx.path_graph(4),C=nx.star_graph(3),D=nx.path_graph(5),F=nx.star_graph(4),G=nx.Graph([(0,1),(0,2),(0,3),(3,4)]),T=nx.complete_graph(3))
def join(s):
 return nx.disjoint_union_all([N[i] for i in s])
L={}
for s in 'EEEEE AEEE EEEEEE AEEEE AAEE BEEE CEEE AAA ABE ACE DEE FEE GEE TEEE'.split():
 g=join(s)
 Z=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
 H=sorted([sorted(e) for e in g.edges()])
 isol='A' if 'A' in s else 'EE'
 tail=s.replace(isol,'',1)
 f=join(tail)
 m=len(f)
 core=sorted([sorted(e) for e in f.edges()])+([[m,m+x+1] for x in range(4)] if isol=='A' else [[m+2*x,m+2*x+1] for x in range(4)])
 L[s]=[H,core,[len(Z),int(len(set(p[0] for p in Z))==len(g))]]
w['long']=L
with open('witnesses.json','w') as f:print(json.dumps(w,indent=2,sort_keys=True),file=f)
