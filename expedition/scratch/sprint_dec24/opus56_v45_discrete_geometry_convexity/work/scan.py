import ast,sys
t=ast.parse(open(sys.argv[1]).read())
W=list(ast.walk(t))
print('asserts',sum(isinstance(n,ast.Assert) for n in W),'floats',sum(isinstance(n,ast.Constant) and isinstance(n.value,(float,complex)) for n in W),
 'float()',sum(isinstance(n,ast.Name) and n.id=='float' for n in W),
 'true div',[n.lineno for n in W if isinstance(n,(ast.BinOp,ast.AugAssign)) and isinstance(n.op,ast.Div)])
def names(x): return {n.id for n in ast.walk(x) if isinstance(n,ast.Name)}
bad=[]
def go(n,outer):
    if isinstance(n,(ast.FunctionDef,ast.Lambda)): outer=set()
    if isinstance(n,ast.For):
        k=names(n.target); bad.extend((n.lineno,v) for v in k&outer if v!='_')
        go(n.iter,outer)
        for c in n.body+n.orelse: go(c,outer|k)
        return
    if isinstance(n,(ast.ListComp,ast.SetComp,ast.GeneratorExp,ast.DictComp)):
        o=set(outer)
        for g in n.generators:
            k=names(g.target); bad.extend((n.lineno,v) for v in k&o if v!='_'); go(g.iter,o); o|=k
            for i in g.ifs: go(i,o)
        for f in ('elt','key','value'):
            if hasattr(n,f): go(getattr(n,f),o)
        return
    for c in ast.iter_child_nodes(n): go(c,outer)
go(t,set()); print('shadowed',bad)
print('imports',sorted({(n.module if isinstance(n,ast.ImportFrom) else n.names[0].name) for n in W if isinstance(n,(ast.Import,ast.ImportFrom))}))
