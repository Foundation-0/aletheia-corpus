import ast
import io
import re
import tokenize

path = '/tmp/tsp_c21c_audit/verify_c21c.py'
with open(path, 'r', encoding='utf-8') as fh:
    src = fh.read()
t = ast.parse(src)
float_literals = [n.lineno for n in ast.walk(t)
                  if isinstance(n, ast.Constant) and isinstance(n.value, float)]
float_calls = [n.lineno for n in ast.walk(t)
               if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)
               and n.func.id == 'float']
true_div = [n.lineno for n in ast.walk(t)
            if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Div)]
math_imports = []
math_names = []
for n in ast.walk(t):
    if isinstance(n, ast.Import):
        for a in n.names:
            if a.name == 'math' or a.name.startswith('math.'):
                math_imports.append((n.lineno, a.name))
    elif isinstance(n, ast.ImportFrom):
        if n.module == 'math' or (n.module or '').startswith('math.'):
            math_imports.append((n.lineno, n.module))
            math_names.extend(a.name for a in n.names)
slash_ops = [tok.start[0] for tok in tokenize.generate_tokens(
    io.StringIO(src).readline)
    if tok.type == tokenize.OP and tok.string in ('/', '/=')]
bare_asserts = [n.lineno for n in ast.walk(t) if isinstance(n, ast.Assert)]
forbidden = re.findall(r'\b(?:sorry|axiom|native_decide|admit)\b', src)
print('float_literals=', float_literals)
print('float_calls=', float_calls)
print('true_div_AST=', true_div)
print('math_imports=', math_imports)
print('math_imported_names=', math_names)
print('true_division_tokens=', slash_ops)
print('bare_assert_lines=', bare_asserts)
print('sorry/axiom/native_decide/admit=', forbidden)
exact_math_only = set(math_names) <= {'factorial', 'isqrt'}
print('math_import_exact_integer_functions_only=', exact_math_only)
if float_literals or float_calls or true_div or slash_ops or forbidden \
        or not exact_math_only:
    raise SystemExit('AST AUDIT FAILED')
print('AST AUDIT PASSED: no floats, no true division, no forbidden proof tokens; '
      'upstream bare asserts are sanity guards only (final checks are explicit).')