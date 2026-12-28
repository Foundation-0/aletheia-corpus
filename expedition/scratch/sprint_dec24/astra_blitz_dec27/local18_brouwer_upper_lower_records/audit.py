from pathlib import Path
import json, csv, re, ast
P=Path('deliverable')
def expect(v,m):
 if not v:raise ValueError(m)
t=json.loads((P/'evidence/table.json').read_text())
rows={(n,d,w):(lo,hi) for n,d,w,lo,hi in t['rows']}
with (P/'evidence/scan.csv').open() as f: comp=list(csv.DictReader(f))
steps=[]
for row in comp:
 key=tuple(int(row[t]) for t in ('n','d','w'))
 m,old=int(row['minimum']),int(row['table_upper'])
 if m<old:
    label='Spectral' if key[1]==10 and key[0]<37 else 'Upper'
    steps.append((key,old,m,label))
for path in sorted((P/'data').glob('code*.txt')):
 key=int(path.stem[4:]),8,7
 steps.append((key,rows[key][0],len(path.read_text().splitlines()),'Lower'))
readme=(P/'README.md').read_text()
log=(P/'evidence/lean.log').read_text()
expect(len(steps)==23 and len(set(t[0] for t in steps))==22,'counts')
for k,old,m,lab in steps:
 n,d,w=k
 name=f'{lab}.A{n}_{d}_{w}'
 text=f'| A({n},{d},{w}) | {old} | '
 text+=f'[{m}](data/code{n}.txt) | {m-old}' if lab=='Lower' else str(m)
 text+=f' | `{name}` |'
 expect(text in readme and readme.count(name+'`')==1,text)
 suffix='depends on axioms: [propext, Classical.choice, Quot.sound]' if lab=='Spectral' else 'does not depend on any axioms'
 expect(f"'{name}' {suffix}" in log,name)
 expect(f'{lab} build and fresh replay exit 0' in log,'exit')
 expect(f'#print axioms {name.split(".")[1]}' in (P/'lean'/f'{lab}.lean').read_text(),name)
for file in (P/'lean').glob('*.lean'):
 s=file.read_text()
 expect(re.findall('^import .*',s,re.M)==['import Init'],file)
 expect(not re.search(r'\b(sorry|axiom|admit|native_decide|implemented_by|extern|unsafe)\b',s),file)
for file in (P/'scripts').glob('*.py'):
 expect(not any(isinstance(node,ast.Assert) for node in ast.walk(ast.parse(file.read_text()))),file)
for file in P.rglob('*'):
 if file.is_dir():continue
 expect(file.suffix not in ('.html','.pyc','.o','.olean'),file)
 content=file.read_text()
 expect(not re.search('(/home/|\u2014|\bASTRA\b|local18_|sprint_dec24)',content,re.I),file)
print('23 claims across 22 cells, matched to table, scan, README, axiom reports and theorem names')
print('Imports, source hygiene and Python checks passed')
