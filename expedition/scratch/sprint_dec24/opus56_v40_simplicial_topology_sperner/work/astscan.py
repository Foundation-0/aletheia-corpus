import ast,sys
for p in sys.argv[1:]:
    t=ast.parse(open(p).read()); r=[]
    for n in ast.walk(t):
        if isinstance(n,ast.Constant) and isinstance(n.value,(float,complex)): r.append(('float',n.lineno))
        if isinstance(n,ast.Assert): r.append(('assert',n.lineno))
        if isinstance(n,ast.Div): r.append(('truediv',))
        if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id in('eval','exec','float'): r.append((n.func.id,n.lineno))
        if isinstance(n,ast.BinOp) and isinstance(n.op,ast.Div): r.append(('div',n.lineno))
    def names(x): return {m.id for m in ast.walk(x) if isinstance(m,ast.Name)}
    def go(node,active):
        if isinstance(node,(ast.FunctionDef,ast.Lambda)): active=set()
        if isinstance(node,ast.For):
            b=names(node.target)
            if b&active: r.append(('shadow',node.lineno,b&active))
            go(node.iter,active)
            for c in node.body+node.orelse: go(c,active|b)
            return
        if isinstance(node,(ast.ListComp,ast.SetComp,ast.GeneratorExp,ast.DictComp)):
            a=set(active)
            for g in node.generators:
                go(g.iter,a); b=names(g.target)
                if b&a: r.append(('shadow',node.lineno,b&a))
                a|=b
                for i in g.ifs: go(i,a)
            for f in ('elt','key','value'):
                if hasattr(node,f): go(getattr(node,f),a)
            return
        if isinstance(node,(ast.Assign,ast.AugAssign)):
            tg=node.targets if isinstance(node,ast.Assign) else [node.target]
            for x in tg:
                if isinstance(x,(ast.Name,ast.Tuple)):
                    b={m.id for m in ast.walk(x) if isinstance(m,ast.Name)}&active
                    if b: r.append(('reassign-loopvar',node.lineno,b))
        for c in ast.iter_child_nodes(node): go(c,active)
    go(t,set()); print(p,r)
