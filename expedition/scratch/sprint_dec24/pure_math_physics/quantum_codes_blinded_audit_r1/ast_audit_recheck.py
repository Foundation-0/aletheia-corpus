"""AST audit of independent_quantum_codes_recheck.py: no floats, no true division, no asserts, stdlib only."""
import ast, sys
src = open("independent_quantum_codes_recheck.py").read()
tree = ast.parse(src)
floats = sum(isinstance(n, ast.Constant) and type(n.value) in (float, complex) for n in ast.walk(tree))
divs = sum(isinstance(n, ast.Div) for n in ast.walk(tree))
asserts = sum(isinstance(n, ast.Assert) for n in ast.walk(tree))
mods = set()
for n in ast.walk(tree):
    if isinstance(n, ast.Import):
        mods |= {a.name for a in n.names}
    if isinstance(n, ast.ImportFrom):
        mods.add(n.module)
fnames = sum(isinstance(n, ast.Name) and n.id in ("float", "complex", "eval", "exec") for n in ast.walk(tree))
cand = "aletheia" in src.split("DEFAULT_DIR")[0] or any("verify_quantum" in m for m in mods)
print("floats=%d true_div=%d assert=%d float/eval names=%d imports=%s candidate_imports=%s"
      % (floats, divs, asserts, fnames, sorted(mods), cand))
sys.exit(0 if floats == divs == asserts == fnames == 0 and not cand else 1)
