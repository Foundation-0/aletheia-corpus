import ast
from pathlib import Path
cases=ast.literal_eval(Path("cases.txt").read_text())
for name,key,items in [
 ('direct.py','ROWS',[f'    {row},' for row in cases]),
 ('shifts.py','DICT',[f'    "n{n}k{k}.txt": ({k+1}, {n}, {o}, {m}),' for n,k,m,o in cases[::-1]]),
 ('check.cpp','CPP',['    {'+', '.join(map(str,row))+'},' for row in cases])]:
 Path('deliverable/src',name).write_text(Path(name+'.in').read_text().replace('@@'+key+'@@','\n'.join(items)))
ordered={tuple(map(int,l.split()[:3])):l for l in Path('old.txt').read_text().splitlines()}
for l in Path('extra.txt').read_text().splitlines():
 ordered[tuple(map(int,l.split()[:3]))]=l
Path('deliverable/restarts.txt').write_text(''.join(ordered[n,k,m]+'\n' for n,k,m,_ in cases))
