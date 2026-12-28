from pathlib import Path
from itertools import combinations
j={6:[118,144,170,196,221,247,273,298,322,351,373],7:[170,208,249,281,317,351,391,430,461,498,523]}
best={}
for f in Path("runs").iterdir():
 if f.suffix=='.log' or not f.stat().st_size:continue
 n,k,m=map(int,f.name.split('.')[:3])
 if (n,k) not in best or m<best[n,k][0]:best[n,k]=(m,f)
s=Path("base.lean").read_text()
data=Path('deliverable/data')
cases=[]
for n,k in sorted(best,key=lambda x:x[::-1]):
 m,f=best[n,k]
 a=[list(map(int,l.split())) for l in f.read_text().splitlines()]
 d=[y-x for row in a for x,y in combinations(row,2)]
 if len(a)!=n or len(set(d))!=len(d) or min(d)<1 or max(d)!=m:raise ValueError(f)
 old={(12,6):292,(14,6):342,(15,6):367,(12,7):422,(7,7):242}.get((n,k),j[k][n-5])
 print(n,k,m,old,len(d),sum(r[-1] for r in a),f)
 cases.append((n,k,m,old))
 (data/f'n{n}k{k}.txt').write_bytes(f.read_bytes())
 t=sum(i<<(10*x) for i,x in enumerate(d,1))
 tag=f'n{n}k{k}'
 rows=',\n   '.join(map(str,a))
 s+=f'''def {tag} : List (List Nat) :=
  [{rows}]

theorem bound_{tag} : Improves {n} {k} {m} {old} := by
  apply certify (rows := {tag}) 0x{t:x}
  · exact shapeOf rfl rfl rfl rfl
  · rfl
  · decide

#print axioms bound_{tag}

'''
Path("deliverable/lean/Triangles.lean").write_text(s+'end Triangles\n')
Path('cases.txt').write_text(str(cases))
