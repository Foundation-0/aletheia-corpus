import ast
from pathlib import Path
shared=ast.parse(Path('common.py').read_text())
names=set()
imports={}
for node in shared.body:
    if isinstance(node,ast.ImportFrom):
        for a in node.names:
            imports[a.name]=node.module
    if isinstance(node,ast.FunctionDef):names.add(node.name)
    if isinstance(node,ast.Assign):
        for t in node.targets:
            if isinstance(t,ast.Name):names.add(t.id)
for p in Path('.').glob('*.py'):
    s=p.read_text()
    if 'from common import *' not in s: continue
    uses={n.id for n in ast.walk(ast.parse(s)) if isinstance(n,ast.Name) and isinstance(n.ctx,ast.Load)}
    lines=[]
    for k in ('torch',):
        if k in uses:lines.append('import '+k)
    for k in sorted(uses & set(imports)-{'Path'}):
        lines.append(f'from {imports[k]} import {k}')
    ks=sorted(names&uses)
    if ks:lines.append('from common import '+', '.join(ks))
    p.write_text(s.replace('from common import *','\n'.join(lines)))
