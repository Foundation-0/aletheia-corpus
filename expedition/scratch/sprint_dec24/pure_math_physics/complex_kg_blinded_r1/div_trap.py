import ast,sys
from fractions import Fraction as F
src=open(sys.argv[1]).read(); t=ast.parse(src); hits=[0,0]
def D(x,y):
    r=x/y; hits[0]+=1
    if type(r) is float: hits[1]+=1
    return r
class V(ast.NodeTransformer):
    def visit_BinOp(s,n):
        s.generic_visit(n)
        return ast.copy_location(ast.Call(ast.Name('_DIVTRAP',ast.Load()),[n.left,n.right],[]),n) if isinstance(n.op,ast.Div) else n
    def visit_AugAssign(s,n):
        s.generic_visit(n)
        return ast.copy_location(ast.Assign([ast.Name(n.target.id,ast.Store())],ast.Call(ast.Name('_DIVTRAP',ast.Load()),[ast.Name(n.target.id,ast.Load()),n.value],[])),n) if isinstance(n.op,ast.Div) else n
sys.argv=['x']+sys.argv[2:]
exec(compile(ast.fix_missing_locations(V().visit(t)),'chk','exec'),{'__name__':'__main__','_DIVTRAP':D})
print("divisions executed %d, float results %d"%tuple(hits))
