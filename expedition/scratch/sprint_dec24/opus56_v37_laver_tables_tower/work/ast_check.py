import ast,sys
t=ast.parse(open(sys.argv[1]).read()); bad=[]
def names(x): return {n.id for n in ast.walk(x) if isinstance(n,ast.Name)}
for n in ast.walk(t):
    if isinstance(n,ast.Assert): bad.append(("assert",n.lineno))
    if isinstance(n,ast.Constant) and isinstance(n.value,(float,complex)): bad.append(("float",n.lineno))
    if isinstance(n,ast.Div): bad.append(("div",))
    if isinstance(n,ast.Name) and n.id=="float": bad.append(("float name",n.lineno))
def walk(n,active):
    if isinstance(n,(ast.FunctionDef,ast.Lambda)):
        a={x.arg for x in n.args.args}
        if a&active: bad.append(("param shadows loop",n.lineno,a&active))
        for c in ast.iter_child_nodes(n): walk(c,set())if isinstance(n,ast.FunctionDef) else walk(c,active|a)
        return
    if isinstance(n,ast.For):
        s=names(n.target)
        if s&active: bad.append(("shadow",n.lineno,s&active))
        walk(n.iter,active)
        for c in n.body+n.orelse: walk(c,active|s)
        return
    if isinstance(n,(ast.ListComp,ast.SetComp,ast.GeneratorExp,ast.DictComp)):
        act=set(active)
        for g in n.generators:
            s=names(g.target)
            if s&act: bad.append(("comp shadow",n.lineno,s&act))
            walk(g.iter,act); act|=s
            for c in g.ifs: walk(c,act)
        for c in ([n.key,n.value] if isinstance(n,ast.DictComp) else [n.elt]): walk(c,act)
        return
    for c in ast.iter_child_nodes(n): walk(c,active)
walk(t,set())
print("AST findings:",bad); sys.exit(bool(bad))
