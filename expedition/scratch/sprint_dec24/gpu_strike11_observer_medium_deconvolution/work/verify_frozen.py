from pathlib import Path
import ast,sys,hashlib
from difflib import unified_diff
work=Path.cwd()
src=Path(sys.argv[1])
out=Path(sys.argv[2])
d=Path('../deliverable/src')
measured=out/'src'
def check(v,msg):
    if not v: raise ValueError(msg)
check((src/'strike11.py').read_bytes()==(measured/'strike11.py').read_bytes()==Path('strike11.py').read_bytes(),'frozen')
def fns(p):
    return {fn.name:ast.dump(fn) for fn in ast.parse(p.read_text()).body if isinstance(fn,(ast.ClassDef,ast.FunctionDef))}
old=fns(src/'strike11.py')
frozen=(src/'strike11.py').read_text().replace('strike11','experiment').replace('hub / "models--Qwen--Qwen2.5-0.5B" / "snapshots" / QREV','next(hub.glob("models--*/snapshots/" + QREV))')
actual=fns(d/'experiment.py')|fns(d/'decisions.py')
for fn in ast.parse(frozen).body:
    if isinstance(fn,(ast.FunctionDef,ast.ClassDef)): check(ast.dump(fn)==actual[fn.name],fn.name)
check(set(actual)==set(old),'scope')
print('all',len(old),'definitions equivalent under output prefix and snapshot locator substitutions')
for name in ('dispatch.py','launch.py','telemetry.py'):
    a=Path(sys.argv[3],name).read_text()
    b=(measured/name).read_text()
    print(''.join(unified_diff(a.splitlines(True),b.splitlines(True),fromfile='original/'+name,tofile='executed/'+name)))
