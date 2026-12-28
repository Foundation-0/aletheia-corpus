from pathlib import Path
import json
g=dict(tuple(map(int,s.split())) for s in open('bounds'))
b={}
for row in open('bong'):
 n,*h=map(int,row.split())
 b.update(enumerate(h,n))
base=Path('../deliverable')
snapshot={'accessed':'2026-12-27','notation':'ex(n,{C3,C4}), number of edges, lower bound','sources':{
'bong':{'title':'Some new upper bounds of ex(n;{C3,C4})','author':'N. H. Bong','url':'https://doi.org/10.1016/j.akcej.2017.03.006','locator':'Table 1, page 259, lower endpoints, tens row plus units column','year':2017},
'gjje':{'title':'Improved lower bounds on the maximum size of graphs with girth 5','authors':'J. Goedgebeur, J. Jooken, G. Joret and T. Van den Eede','url':'https://arxiv.org/pdf/2508.05562v2#page=4','doi':'10.1080/10586458.2026.2731953','version':'2026-09-22','locator':'Table 1, New column','sha256':'5f589cf67f954bf97816eba7d09e18d6ec75de76f748477f1081d3be2e42919d'},
'pullagurla':{'title':'New bounds and exact values in extremal graph theory, Ramsey theory and combinatorial design','author':'Aditya Reddy Pullagurla','url':'https://doi.org/10.5281/zenodo.25607898','version':'3, 2026-12-24','locator':'Table 10 and section 5.7. Supplement, results/girth5/README.md, all entries here include the additional class B rows.','archive_sha256':'c99a2c56fac502607c59bcbe452f422906537c6128fc99b91af5f8b264b4ccfe','entries':{124:630,132:684,134:695,136:706,137:712,187:1095,188:1102,189:1108,190:1115,191:1122,192:1130,193:1137,194:1144,195:1152,196:1160,197:1168,198:1177,199:1185,200:1193,201:1200,202:1207}},
'notebook':{'title':'Extremal girth 5 problem','url':'https://github.com/google-deepmind/alphaevolve/blob/c42694909d50f92cb01c2d50916f022b1c7e74d1/maths/extremal_girth_5/verification.ipynb','locator':'Opening table and data cell, all seven orders','sha256':'3a3ed2a82b62332804ccaf77d76a818cfc6a1a89a13d6838cfc911a9c7962df0','entries':{73:280,85:356,101:462,145:784,163:949,197:1195,203:1257}}
}}
snapshot['table_columns']=['vertices','bong','gjje']
snapshot['table']=[[n,b[n],g[n]] for n in range(136,172)]
(base/'data/sources.json').write_text(json.dumps(snapshot,ensure_ascii=False,indent=2)+'\n')
s=Path('header').read_text()
lines=iter((base/'data/edges.txt').read_text().splitlines())
claims=[]
for h in lines:
 n,m=map(int,h.split())
 a=[set() for _ in range(n)]
 for _ in range(m):
  i,j=map(int,next(lines).split())
  a[i].add(j)
  a[j].add(i)
 u=sum(int.from_bytes(bytes([len(b),*sorted(b)]),'little')<<(128*i) for i,b in enumerate(a))
 v=sum(sum(1<<x for x in b)<<(192*i) for i,b in enumerate(a))
 p=max(b[n],g[n],*[c.get('entries',{}).get(n,0) for c in snapshot['sources'].values()])
 claims.append((n,p,m))
 s+=f"""def code{n} : Nat := {hex(u)}
def table{n} : Nat := {hex(v)}

theorem graph{n} : Witness (lists code{n}) {n} {m} :=
  sound (lists code{n}) (row table{n}) {n} {m} (by decide +kernel) (by decide +kernel)

theorem bound{n} : Attainable {n} {m} ∧ {p} < {m} :=
  ⟨⟨_, graph{n}⟩, by decide⟩

#print axioms graph{n}
#print axioms bound{n}

"""
(base/'lean/Girth.lean').write_text(s+'end Girth\n')
(base/'data/claims.txt').write_text(''.join(f'{n} {p} {m}\n' for n,p,m in claims))
print(claims)
