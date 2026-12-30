"""Static checks for both A2 entry points. Use the interpreter's lexical symbol tables."""
import ast
import builtins
import inspect
import json
from pathlib import Path
import symtable
import sys
from collections import Counter

here = Path(__file__).resolve().parents[1]
pilot, zoo = "pilot_a2_stage1_v1_1", "zoo_replay_a2_v1_1"
sources = {m:(here / (m+".py")).read_text() for m in (pilot,zoo)}
trees = {m:ast.parse(s, m) for m,s in sources.items()}
tables = {m:symtable.symtable(s,m,"exec") for m,s in sources.items()}
defs = {}
for module, tree in trees.items():
    for node in ast.walk(tree):
        if isinstance(node, (ast.Assert, ast.Lambda, ast.AsyncFunctionDef)):
            raise ValueError((module,node.lineno,type(node)))
        if isinstance(node, ast.FunctionDef):
            if (module,node.name) in defs:
                raise ValueError("ambiguous function name")
            # Compile only a stub with the exact source parameters and default positions.
            args = ast.parse("def f("+ast.unparse(node.args)+"):\n pass").body[0].args
            args.defaults = [ast.Constant(None) for _ in args.defaults]
            args.kw_defaults = [ast.Constant(None) if k else None for k in args.kw_defaults]
            ns = {}
            exec("def f("+ast.unparse(args)+"):\n pass",ns)
            defs[module,node.name] = inspect.signature(ns["f"])

def bound(tab,name):
    if name not in tab.get_identifiers():
        return False
    s = tab.lookup(name)
    return s.is_parameter() or s.is_assigned() or s.is_imported() or s.is_namespace()

class Audit(ast.NodeVisitor):
    def __init__(self,m):
        self.m = m
        self.stack = [tables[m]]
        self.used = set()
        self.loads = Counter()
        self.calls = []
        self.functions = []
        self.imports = {}
        self.types = {"self"}
        self.inline = []
        for n in ast.walk(trees[m]):
            if isinstance(n,ast.ImportFrom) and n.module in tables:
                for a in n.names:
                    if (n.module,a.name) not in defs:
                        raise NameError(a.name)
                    self.imports[a.asname or a.name] = (n.module,a.name)
            if isinstance(n,ast.Assign) and isinstance(n.value,ast.Call) and ast.unparse(n.value.func)=="Calibration":
                self.types.add(n.targets[0].id)

    def enter(self,n,name):
        t = next(x for x in self.stack[-1].get_children()
                 if x.get_name()==name and x.get_lineno()==n.lineno and x.get_id() not in self.used)
        self.used.add(t.get_id())
        self.stack.append(t)

    def visit_FunctionDef(self,n):
        for d in n.args.defaults+n.args.kw_defaults:
            if d is not None:
                self.visit(d)
        self.enter(n,n.name)
        self.functions.append(n.name)
        for s in n.body:
            self.visit(s)
        self.stack.pop()

    def visit_ClassDef(self,n):
        self.enter(n,n.name)
        for s in n.body:
            self.visit(s)
        self.stack.pop()

    def comprehension(self,n):
        self.visit(n.generators[0].iter)
        generator = isinstance(n,ast.GeneratorExp)
        if generator:
            self.enter(n,"genexpr")
        else:
            self.inline.append(set())  # PEP 709 in Python 3.12
        for i,g in enumerate(n.generators):
            if i:
                self.visit(g.iter)
            self.visit(g.target)
            if not generator:
                self.inline[-1].update(x.id for x in ast.walk(g.target) if isinstance(x,ast.Name))
            for cond in g.ifs:
                self.visit(cond)
        if isinstance(n,ast.DictComp):
            self.visit(n.key)
            self.visit(n.value)
        else:
            self.visit(n.elt)
        if generator:
            self.stack.pop()
        else:
            self.inline.pop()
    visit_DictComp = visit_ListComp = visit_SetComp = visit_GeneratorExp = comprehension

    def visit_Name(self,n):
        if not isinstance(n.ctx,ast.Load):
            return
        name = n.id
        if any(name in scope for scope in self.inline):
            self.loads["comprehension"] += 1
            return
        tab = self.stack[-1]
        s = tab.lookup(name)
        if s.is_global():
            if bound(self.stack[0],name):
                kind = "module"
            elif hasattr(builtins,name) or name in {"__file__","__name__"}:
                kind = "builtin_or_runtime"
            else:
                raise NameError((self.m,n.lineno,name))
        elif s.is_free() and any(bound(t,name) for t in self.stack[1:-1]):
            kind = "closure"
        elif bound(tab,name):
            kind = "parameter" if s.is_parameter() else "import" if s.is_imported() else "local"
        else:
            raise NameError((self.m,n.lineno,name))
        self.loads[kind] += 1

    def visit_Attribute(self,n):
        if self.m==zoo and isinstance(n.value,ast.Name) and n.value.id=="p" and not bound(tables[pilot],n.attr):
            raise AttributeError((n.lineno,n.attr))
        self.generic_visit(n)

    def visit_Call(self,n):
        f = n.func
        target = None
        implicit = 0
        if isinstance(f,ast.Name):
            if f.id=="Calibration":
                target,implicit = (pilot,"__init__"),1
            elif f.id in self.imports:
                target = self.imports[f.id]
            elif (self.m,f.id) in defs:
                target = self.m,f.id
        elif isinstance(f,ast.Attribute) and isinstance(f.value,ast.Name):
            if f.value.id=="p" and self.m==zoo:
                target = pilot,f.attr
            elif f.value.id in self.types and self.m==pilot:
                target,implicit = (pilot,f.attr),1
            elif f.value.id=="pool" and f.attr=="map":
                cb = n.args[0].id
                defs[self.m,cb].bind(*n.args[1:])
                self.calls.append([n.lineno,"map callback "+cb])
        if target:
            if target not in defs:
                raise AttributeError((self.m,n.lineno,target))
            if any(isinstance(a,ast.Starred) for a in n.args) and target!=(pilot,"finite"):
                raise ValueError("unchecked expansion")
            if any(k.arg is None for k in n.keywords):
                raise ValueError("unchecked kwargs")
            try:
                defs[target].bind(*([None]*implicit+n.args), **{k.arg:k.value for k in n.keywords})
            except Exception as e:
                raise TypeError((self.m,n.lineno,target)) from e
            self.calls.append([n.lineno,ast.unparse(f)])
        self.generic_visit(n)

    def run(self):
        tree = trees[self.m]
        self.visit(tree)
        total = sum(isinstance(n,ast.Name) and isinstance(n.ctx,ast.Load) for n in ast.walk(tree))
        if total!=sum(self.loads.values()):
            raise ValueError("load coverage")
        return dict(functions=self.functions,loads=total,resolution=self.loads,internal_calls=len(self.calls),
                    sites=self.calls,asserts=0)

before = (here/"stage1_a2.json").read_bytes()
after = (here/"stage1_a2_v1_1.json").read_bytes()
pin = b"[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2"
if before.count(pin)!=1 or before.replace(pin,pin+b"-v1_1")!=after:
    raise ValueError("config drift")
print(json.dumps(dict(status="PASS",config_change="output only",modules={m:Audit(m).run() for m in trees}),indent=2))
