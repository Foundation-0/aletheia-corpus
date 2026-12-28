import ast,sys,pathlib
bad=0
def names(t): return {n.id for n in ast.walk(t) if isinstance(n,ast.Name)}
def walk(node,outer):
    global bad
    for ch in ast.iter_child_nodes(node):
        o=outer
        if isinstance(ch,(ast.FunctionDef,ast.Lambda)): o=set()
        if isinstance(ch,ast.For):
            t=names(ch.target)-{'_'}
            if t&outer: print('SHADOW',f,ch.lineno,t&outer); bad+=1
            o=outer|t
        if isinstance(ch,(ast.ListComp,ast.SetComp,ast.DictComp,ast.GeneratorExp)):
            t=set()
            for g in ch.generators:
                n=names(g.target)-{'_'}
                if n&(outer|t): print('SHADOW',f,ch.lineno,n&(outer|t)); bad+=1
                t|=n
            o=outer|t
        walk(ch,o)
for f in sys.argv[1:]:
    T=ast.parse(open(f).read())
    for n in ast.walk(T):
        if isinstance(n,ast.Assert): print('ASSERT',f,n.lineno);bad+=1
        if isinstance(n,ast.Constant) and type(n.value) in(float,complex): print('FLOAT',f,n.lineno);bad+=1
        if isinstance(n,ast.Call):
            nm=getattr(n.func,'id',getattr(n.func,'attr',''))
            if nm in('eval','exec','compile','float','system','Popen','__import__') : print('CALL',f,n.lineno,nm);bad+=1
        if isinstance(n,ast.BinOp) and isinstance(n.op,ast.Div):
            print('DIV',f,n.lineno,ast.unparse(n)[:60])
    walk(T,set())
print('bad',bad)
