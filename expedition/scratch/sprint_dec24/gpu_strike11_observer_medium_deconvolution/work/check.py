from pathlib import Path
import re,ast,gzip,json,hashlib
d=Path('../deliverable')
def require(x,msg):
    if not x: raise ValueError(msg)
pattern=re.compile(r'GPU_STRIKE|STRIKE|LPI-?\d|OPUS56|EXP-Q|SOP-|CS-|Track S|/home/|—|qwen|dory|spheremap|nvidia|nemotron|openai|codex|claude|gemini|aletheia|astra_|shahid|moissanite',re.I)
def names(n):
    return {i.id for i in ast.walk(n) if isinstance(i,ast.Name) and isinstance(i.ctx,ast.Store)}
def visit(n,parents):
    require(not isinstance(n,ast.Assert),(f,n.lineno if hasattr(n,'lineno') else None))
    if isinstance(n,(ast.For,ast.AsyncFor,ast.comprehension)):
        here=names(n.target)
        require(not parents&here, (f,n.target.lineno,parents&here))
        parents=parents|here
    if isinstance(n,(ast.ListComp,ast.SetComp,ast.DictComp,ast.GeneratorExp)):
        seen=set()
        for gen in n.generators:
            require(not names(gen.target)&seen,(f,gen.target.lineno))
            seen.update(names(gen.target))
        for field in ('key','value','elt'):
            if hasattr(n,field): visit(getattr(n,field),parents|seen)
    for child in ast.iter_child_nodes(n): visit(child,parents)
files=[]
for f in sorted(d.rglob('*')):
    require(not f.is_symlink() and f.name not in ('.lake','__pycache__'),f)
    if not f.is_file():continue
    files.append(f)
    require(f.suffix in ('.md','.sh','.py','.cu','.gz','.mib','.util','.json','.svg') or f.name=='SHA256SUMS',f)
    raw=f.read_bytes()
    require(not raw.startswith(b'\x7fELF'),f)
    if f.suffix=='.gz':
        require(raw[3]&8==0,'gzip original name')
        raw=gzip.decompress(raw)
    s=raw.decode()
    leak=pattern.search(str(f)+' '+s)
    if leak:raise ValueError((f, leak.group()))
    if f.suffix=='.py':
        tree=ast.parse(s)
        compile(tree,str(f),'exec')
        visit(tree,set())
    if f.suffix=='.json':json.loads(s)
size=sum(f.stat().st_size for f in files)
require(size<15*2**20,size)
print('files',len(files),'bytes',size,'Python',len(list(d.rglob('*.py'))),'zero leaks, artifacts, asserts or nested loop name collisions')
if (d/'SHA256SUMS').exists():
    lines=(d/'SHA256SUMS').read_text().splitlines()
    expected={hashlib.sha256(f.read_bytes()).hexdigest()+'  '+str(f.relative_to(d)) for f in files if f.name!='SHA256SUMS'}
    require(len(expected)==len(lines) and expected==set(lines),'coverage')
