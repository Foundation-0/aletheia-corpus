"""Exploratory: mechanical AST mutants of one module, run on the shipped battery. argv: deliverable dir, module, shard, shards"""
import ast, copy, sys, signal
sys.path.insert(0, sys.argv[1])
import mutation_tests as M
mod, sh, n = sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
SRC = {k: open(f"{sys.argv[1]}/{k}.py").read() for k in (M.IR, M.DOM, M.CHK, M.SUITE)}
D = M.reference(SRC); D["true"] = {k: v for k, v in D["true"].items() if k not in M.SLOW}
tree = ast.parse(SRC[mod]); nodes = list(ast.walk(tree)); muts = []
CMP = {ast.Lt: [ast.LtE], ast.LtE: [ast.Lt], ast.Gt: [ast.GtE], ast.GtE: [ast.Gt], ast.Eq: [ast.NotEq], ast.NotEq: [ast.Eq], ast.Is: [ast.IsNot], ast.IsNot: [ast.Is], ast.In: [ast.NotIn], ast.NotIn: [ast.In]}
BIN = {ast.Add: ast.Sub, ast.Sub: ast.Add, ast.Mult: ast.Add, ast.Div: ast.Mult}
for i, x in enumerate(nodes):
    if isinstance(x, ast.Compare):
        for j, o in enumerate(x.ops):
            for r in CMP[type(o)]: muts.append((i, "cmp", (j, r)))
    if isinstance(x, ast.BoolOp):
        muts.append((i, "boolswap", 0)); muts += [(i, "booldrop", j) for j in range(len(x.values))]
    if isinstance(x, ast.BinOp) and type(x.op) in BIN: muts.append((i, "bin", BIN[type(x.op)]))
    if isinstance(x, ast.IfExp): muts += [(i, "if", 0), (i, "if", 1)]
    if isinstance(x, ast.Constant) and type(x.value) is int: muts += [(i, "const", 1), (i, "const", -1)]
    if isinstance(x, ast.Call) and getattr(x.func, "id", "") in ("min", "max", "all", "any"): muts.append((i, "fn", {"min": "max", "max": "min", "all": "any", "any": "all"}[x.func.id]))
    if isinstance(x, ast.UnaryOp): muts.append((i, "unary", 0))
def build(i, kind, a):
    t = copy.deepcopy(tree); x = list(ast.walk(t))[i]; new = None
    if kind == "cmp": x.ops[a[0]] = a[1]()
    elif kind == "boolswap": x.op = ast.Or() if isinstance(x.op, ast.And) else ast.And()
    elif kind == "booldrop": x.values.pop(a)
    elif kind == "bin": x.op = a()
    elif kind == "if": x.test = ast.Constant(bool(a))
    elif kind == "const": x.value += a
    elif kind == "fn": x.func.id = a
    elif kind == "unary":
        x.op, x.operand = (ast.UAdd(), x.operand) if isinstance(x.op, ast.USub) else (ast.Not(), ast.UnaryOp(ast.Not(), x.operand))
    if kind == "booldrop" and len(x.values) == 1: x.values.append(ast.Constant(isinstance(x.op, ast.And)))
    return ast.unparse(ast.fix_missing_locations(t)), x
def f(*_): raise M.OutOfTime
signal.signal(signal.SIGPROF, f)
tot = 0
for k, m in enumerate(muts):
    if k % n != sh: continue
    tot += 1; src, x = build(*m)
    try: s, c = M.load(dict(SRC, **{mod: src}))
    except Exception: continue
    signal.setitimer(signal.ITIMER_PROF, 8)
    try: why = M.battery(s, c, D, mod != M.CHK)
    except M.OutOfTime: why = "time"
    except Exception as e: why = "crash"
    signal.setitimer(signal.ITIMER_PROF, 0)
    if why is None: print(f"SURVIVE L{nodes[m[0]].lineno} {m[1]} {getattr(m[2],'__name__',m[2])}: {ast.unparse(nodes[m[0]])[:150]}", flush=True)
print("TOTAL", tot, flush=True)
