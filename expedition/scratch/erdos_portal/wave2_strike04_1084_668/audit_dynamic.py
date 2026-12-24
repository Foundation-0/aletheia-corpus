"""Check runtime divisions on the committed study, including its isolated oracle."""
import ast
import builtins
import json
from pathlib import Path
import runpy
import operator
from collections import Counter

here=Path(__file__).resolve().parent
folder=here/'replay'
reference=json.loads((folder/'CERT.json').read_bytes())
real_compile=builtins.compile
observed=Counter()

def exact_quotient(x,y):
    value=operator.truediv(x,y)
    observed[type(value).__name__]+=1
    if isinstance(value,(complex,float)):
        raise AssertionError(('inexact division',x,y))
    return value

class Exact(ast.NodeTransformer):
    def visit_BinOp(self,node):
        self.generic_visit(node)
        if isinstance(node.op,ast.Div):
            return ast.copy_location(ast.Call(func=ast.Name('checked_div',ast.Load()),
                                              args=[node.left,node.right],keywords=[]),node)
        return node
    def visit_AugAssign(self,node):
        if isinstance(node.op,ast.Div):
            raise AssertionError('unmonitored augmented quotient')
        return self.generic_visit(node)
    def visit_Constant(self,node):
        if isinstance(node.value,(complex,float)):
            raise AssertionError('literal')
        return node
    def visit_Assert(self,node):
        raise AssertionError('bare assertion')

def audited_compile(src,path,mode,flags=0,dont_inherit=False,optimize=-1,**kw):
    if not str(path).startswith(str(folder)) or isinstance(src,ast.AST):
        return real_compile(src,path,mode,flags,dont_inherit,optimize,**kw)
    tree=real_compile(src,path,mode,ast.PyCF_ONLY_AST)
    obj=ast.fix_missing_locations(Exact().visit(tree))
    return real_compile(obj,path,mode,flags,dont_inherit,optimize,**kw)

builtins.checked_div=exact_quotient
builtins.compile=audited_compile
for module,key in [('lattices','lattices'),('classify','plane'),('extensions','extensions'),
                   ('contact','bounds'),('three','bounds'),('mutants','mutants')]:
    import io,contextlib
    stream=io.StringIO()
    with contextlib.redirect_stdout(stream):
        runpy.run_path(str(folder/(module+'.py')),run_name='__main__')
    out=json.loads(stream.getvalue())
    expected=reference[key]
    if module=='three':expected=expected['3']
    elif module=='contact':expected={k: v for k,v in expected.items() if k!='3'}
    if out!=expected:
        raise AssertionError(module)
stats=runpy.run_path(str(folder/'oracle.py'))['main'](reference)
if stats!=reference['oracle'] or observed['Fraction']<100:
    raise AssertionError('oracle')
print(json.dumps(observed,sort_keys=True))
