import json,itertools,networkx as nx
from math import comb
from fractions import Fraction
def fmt(g):return sorted([sorted(e) for e in g.edges()])
def tags(g):
 a=nx.isomorphism.GraphMatcher(g,g)
 L=list(a.isomorphisms_iter())
 return [len(L),int(len({p[0] for p in L})==len(g))]
b=json.load(open('survey.json'))
C={}
for s in b['targets']:
 g=nx.Graph(zip(map(int,s[::2]),map(int,s[1::2])))
 C[s]=tags(g)
R={}
def add(n,g,t=1):
 R[n]=dict(h=fmt(g),group=tags(g),copies=t)
for i in range(1,7):
 add(str(i)+'K2',nx.disjoint_union_all([nx.path_graph(2)]*i),i)
for j in (3,4):
 for t in (1,2,3):
    add(str(t)+'K'+str(j),nx.disjoint_union_all([nx.complete_graph(j)]*t),t)
for i in [4,5,6,7,8]:
 add('C'+str(i),nx.cycle_graph(i))
add('prism',nx.circular_ladder_graph(3))
add('Q3',nx.circular_ladder_graph(4))
add('K33',nx.complete_bipartite_graph(3,3))
add('Petersen',nx.petersen_graph())
add('diamond',nx.diamond_graph())
add('K23',nx.complete_bipartite_graph(2,3))
add('K3+K2',nx.disjoint_union(nx.complete_graph(3),nx.path_graph(2)))
add('rigid',nx.Graph(zip(map(int,'021425343545'[::2]),map(int,'021425343545'[1::2]))))
for r in R.values():
 k=len(r['h'])//r['copies']
 t=r['copies']
 def val(p,j):
    q=p**k
    return sum(comb(t+2*j,i)*q**i*(1-q)**(t+2*j-i) for i in range(t+j,t+2*j+1))/q**t
 r['ratios']=[[str(val(Fraction(p,4),j)) for j in range(1,4)] for p in (1,2,3)]
w=dict(groups=C,panels=R,extras={'seven':['0123','010412233456',[0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24,32]]},
       base=dict(m=7,vertices=14,edges=70,group=28,matchings=2390480,barrier=2097152,pairs=2390480**2),
       square=dict(vertices=32,edges=432,group=64,matchings=22481059424730751232),
       controls=[42,22,7,1])
with open('witnesses.json','w') as f:
    for i,line in enumerate(json.dumps(w,sort_keys=True,indent=2).splitlines()):print(line,file=f)
