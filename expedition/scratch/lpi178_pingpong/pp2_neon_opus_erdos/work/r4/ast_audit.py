import ast, sys
src = open(sys.argv[1], encoding="utf-8").read()
t = ast.parse(src)
asserts = [n.lineno for n in ast.walk(t) if isinstance(n, ast.Assert)]
floats = [n.lineno for n in ast.walk(t) if isinstance(n, ast.Constant) and isinstance(n.value, (float, complex))]
fnames = [n.lineno for n in ast.walk(t) if isinstance(n, ast.Name) and n.id in ("float", "complex")]
truediv = [n.lineno for n in ast.walk(t) if (isinstance(n, ast.BinOp) and isinstance(n.op, ast.Div)) or (isinstance(n, ast.AugAssign) and isinstance(n.op, ast.Div))]
imports = sorted({a.name for n in ast.walk(t) if isinstance(n, ast.Import) for a in n.names} | {n.module for n in ast.walk(t) if isinstance(n, ast.ImportFrom)})
attrs = sorted({n.attr for n in ast.walk(t) if isinstance(n, ast.Attribute) and n.attr in ("sqrt","pi","cos","sin","exp","log","random","system","popen","run","eval","exec")})
calls = sorted({n.func.id for n in ast.walk(t) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("eval","exec","compile","__import__","open")})
print("asserts", asserts); print("float_consts", floats); print("float_names", fnames); print("truediv", truediv)
print("imports", imports); print("suspicious_attrs", attrs); print("dyn_calls", calls)
