import ast,sys
t=ast.parse(open(sys.argv[1]).read())
names=lambda n:{x.id for x in ast.walk(n) if isinstance(x,ast.Name)}
print('asserts',sum(isinstance(n,ast.Assert) for n in ast.walk(t)),'floats',sum(isinstance(n,ast.Constant) and isinstance(n.value,float) for n in ast.walk(t)),'truediv',[n.lineno for n in ast.walk(t) if isinstance(n,ast.BinOp) and isinstance(n.op,ast.Div)])
print('imports',sorted({(a.name if isinstance(n,ast.Import) else n.module) for n in ast.walk(t) if isinstance(n,(ast.Import,ast.ImportFrom)) for a in n.names}))
def walk(node,outer):
    if isinstance(node,(ast.FunctionDef,ast.Lambda)): outer=set()
    if isinstance(node,ast.For):
        v=names(node.target)
        if v&outer: print('shadow',node.lineno,v&outer)
        walk_children(node,outer|v); return
    if isinstance(node,(ast.ListComp,ast.SetComp,ast.GeneratorExp,ast.DictComp)):
        cur=set(outer)
        for g in node.generators:
            v=names(g.target)
            if v&cur: print('shadow comp',node.lineno,v&cur)
            walk(g.iter,cur); cur|=v
            for c in g.ifs: walk(c,cur)
        for f in ('elt','key','value'):
            if hasattr(node,f): walk(getattr(node,f),cur)
        return
    walk_children(node,outer)
def walk_children(n,o):
    for c in ast.iter_child_nodes(n): walk(c,o)
walk(t,set())
