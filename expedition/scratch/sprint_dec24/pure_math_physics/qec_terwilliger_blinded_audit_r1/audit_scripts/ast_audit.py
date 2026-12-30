import ast, sys
from pathlib import Path
S = Path(sys.argv[1])
for name in ["verify_qec_terwilliger.py", "independent_recheck.py", "mutate_qec_terwilliger.py", "run_r4.py", "generate_qec_terwilliger.py"]:
    tree = ast.parse((S / name).read_bytes())
    floats = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Constant) and type(n.value) in (float, complex)]
    divs = [n.lineno for n in ast.walk(tree) if isinstance(n, (ast.BinOp, ast.AugAssign)) and isinstance(n.op, ast.Div)]
    pows = [ast.unparse(n) for n in ast.walk(tree) if isinstance(n, (ast.BinOp,)) and isinstance(n.op, ast.Pow)]
    asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    imps = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.Import): imps |= {a.name.split('.')[0] for a in n.names}
        if isinstance(n, ast.ImportFrom): imps.add((n.module or '').split('.')[0])
    nonstd = sorted(i for i in imps if i not in sys.stdlib_module_names)
    calls = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.Call):
            f = n.func
            nm = f.attr if isinstance(f, ast.Attribute) else getattr(f, 'id', None)
            if nm in ("open", "write_bytes", "write_text", "mkdir", "unlink", "chmod", "rename", "replace", "rmtree", "copyfile", "copytree", "eval", "exec", "compile", "__import__", "system", "run", "Popen", "float", "truediv"):
                calls.add((nm, n.lineno))
    print(f"{name}: floats={floats} truediv={divs} asserts={asserts} nonstdlib={nonstd} imports={sorted(imps)}")
    print("   sensitive calls:", sorted(calls))
    print("   pow exprs:", sorted(set(pows)))
