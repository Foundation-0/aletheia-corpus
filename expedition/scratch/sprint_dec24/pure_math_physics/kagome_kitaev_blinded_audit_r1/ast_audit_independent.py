#!/usr/bin/env python3
"""Static audit of the independent recheck: float literals, asserts, imports, divisions."""
import ast, sys
from pathlib import Path
p = Path(__file__).resolve().parent / "independent_kagome_kitaev_recheck.py"
tree = ast.parse(p.read_bytes())
nodes = list(ast.walk(tree))
floats = [n.lineno for n in nodes if isinstance(n, ast.Constant) and type(n.value) in (float, complex)]
asserts = [n.lineno for n in nodes if isinstance(n, ast.Assert)]
imports = set()
for n in nodes:
    if isinstance(n, ast.Import):
        imports |= {a.name.split(".")[0] for a in n.names}
    elif isinstance(n, ast.ImportFrom):
        imports.add(n.module.split(".")[0])
divs = [n.lineno for n in nodes if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Div)]
calls_float = [n.lineno for n in nodes if isinstance(n, ast.Call) and getattr(n.func, "id", "") == "float"]
kit = [f for f in tree.body if isinstance(f, ast.FunctionDef) and f.name == "kitaev_numeric"][0]
kit_lines = range(kit.lineno, kit.end_lineno + 1)
print("float_literals=%d assert=%d float()_calls=%d" % (len(floats), len(asserts), len(calls_float)))
print("imports=%s nonstdlib=%s" % (sorted(imports), sorted(imports - sys.stdlib_module_names)))
print("true_div total=%d, inside decimal-only kitaev_numeric=%d, elsewhere (Fraction operands)=%d"
      % (len(divs), sum(l in kit_lines for l in divs), sum(l not in kit_lines for l in divs)))
print("candidate imports: %s" % ("none" if not any("verify_kagome" in ast.unparse(n) for n in nodes if isinstance(n, (ast.Import, ast.ImportFrom))) else "PRESENT"))
for l in divs:
    if l not in kit_lines:
        print("  div line %d: %s" % (l, p.read_text().splitlines()[l - 1].strip()))
