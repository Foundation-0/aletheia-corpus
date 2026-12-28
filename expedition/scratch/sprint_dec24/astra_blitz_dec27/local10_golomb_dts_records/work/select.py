from pathlib import Path
from collections import Counter
exec(Path('generate.py').read_text().split("if __name__")[0])
results={}
for f in ['new','extra','more2']:
    for row in Path(f).read_text().splitlines():
        g,n,m,s,*marks=map(int,row.split())
        if (g,n) not in results or results[g,n][0]>m: results[g,n]=[m,s,*marks]
pub={(2,20):162,(2,21):174,**{(3,i):v for i,v in enumerate([87,116,122,129,144,150,161,189,197,216],19)}}
if results.keys()!=pub.keys(): raise RuntimeError('missing rows')
parents={}
for line in Path('bounds').read_text().splitlines():
    g,n,d=map(int,line.split()[:3]);parents[g,n]=d
out=Path('../deliverable')
lean=Path('core.lean').read_text()+Path('shift.lean').read_text()
data='';summary=[];totals=Counter()
for (g,n),(m,s,*marks) in sorted(results.items()):
    b=parents[g,n]
    key=f'{g}_{n}'
    lean+=render(g,n,m,marks,b,pub[g,n])
    lean+=f"""
theorem interval{key} : Packs {g} {n} {m+1} :=
  bound{key}.1.interval

#print axioms interval{key}
"""
    data+=' '.join(map(str,[g,n,m,s,*marks]))+'\n'
    c=Counter(y-x for x in marks for y in marks if y>x)
    totals.update(dict(pairs=sum(c.values()),vacancies=m+1-n,distances=m,marks=n,saved=pub[g,n]-m))
    summary.append(f'| {g} | {n} | {pub[g,n]} | {b} | {m} | {m+1} | {pub[g,n]-m} | {n*(n-1)//2} |')
    print(g,n,m,s,pub[g,n],b,Counter(c.values()))
print(totals)
Path('rows').write_text('\n'.join(summary)+'\n')
(out/'lean/Rulers.lean').write_text(lean+'\nend Thin\n')
(out/'data/rulers.txt').write_text(data)
