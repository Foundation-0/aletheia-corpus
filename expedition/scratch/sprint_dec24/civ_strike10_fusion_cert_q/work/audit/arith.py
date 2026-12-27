from pathlib import Path
from fractions import Fraction
import ast,sys
count=0
def divide(a,b,lineno):
    global count
    if isinstance(a, Path):return a/b
    if not isinstance(a,Fraction) and not isinstance(b,Fraction):raise AssertionError((a,b,lineno))
    count+=1
    value=a/b
    if not isinstance(value,Fraction):raise AssertionError(lineno)
    return value
class Walk(ast.NodeTransformer):
    def visit_BinOp(self,node):
        self.generic_visit(node)
        if isinstance(node.op,ast.Div):return ast.copy_location(ast.Call(ast.Name('divide',ast.Load()),[node.left,node.right,ast.Constant(node.lineno)],[]),node)
        return node
for name in ['fusion_cert_engine.py','check_fusion_certificate.py']:
    p=Path(name).resolve()
    d={'__name__':'audit','__file__':str(p),'divide':divide}
    tree=ast.fix_missing_locations(Walk().visit(ast.parse(p.read_bytes())))
    exec(compile(tree,name,'exec'),d)
    if name.startswith('fusion'):
        dest=Path('../work/audit/regenerated')
        d['OUT']=dest
        if d['main']([]):raise AssertionError(name)
        for f in Path('certificates').glob('*.json'):
            if (dest/f.name).read_bytes()!=f.read_bytes():raise AssertionError(f.name)
    else:
        if d['main'](['--all']):raise AssertionError(name)
    print(name,count,'exact divisions')
    count=0
