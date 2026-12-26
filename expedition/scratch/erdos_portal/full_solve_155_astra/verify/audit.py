"""Sanity checks for the exact-integer computation and proof source tree."""
import ast
import hashlib
import pathlib
import re
import sys

verify = pathlib.Path(__file__).resolve().parent
root = verify.parent
if not sys.dont_write_bytecode:
    raise SystemExit("run with python3 -I -B")
extra = root.joinpath('explore')
for py in (verify.joinpath('make_inputs.py'),verify.joinpath('oracle_b.py'),extra.joinpath('moves.py')):
    for node in ast.walk(ast.parse(py.read_text())):
        if isinstance(node,(ast.Assert,ast.Div)):
            raise SystemExit((py,node))
        if isinstance(node,ast.Constant) and type(node.value) in (float,complex):
            raise SystemExit((py,node))
        if isinstance(node,ast.Call) and isinstance(node.func,ast.Name) and node.func.id in ('float','complex'):
            raise SystemExit((py,node))
src = '\n'.join(p.read_text() for p in [verify.joinpath('oracle_a.cpp'),*extra.glob('*.cpp')])
raw = re.sub(r'//[^\n]*|/\*.*?\*/|"(?:[^"\\]|\\.)*"', '', src, flags=re.S)
if re.search(r'\b(?:float|double|assert|atof|strtod)\b|\b\d+\.\d*|\.\d+|\b\d+[eE][+-]?\d+',raw):
    raise SystemExit("unexpected C++ token")
for lean in (root/'lean').glob('*.lean'):
    if re.search(r'\b(?:sorry|admit|sorryAx|axiom|native_decide)\b',lean.read_text()):
        raise SystemExit(lean)
for path in root.rglob('*'):
    if path.name == '__pycache__' or path.suffix == '.pyc':
        raise SystemExit(path)
outputs = [(verify / (letter+digit+'.txt')).read_bytes() for letter in 'ab' for digit in '123']
if len(set(outputs)) != 1 or not outputs[0].endswith(b'PASS 12 32\n'):
    raise SystemExit('parity failed')
print('CORE_FLOATS=0 BARE_ASSERTS=0 PYCACHE=0 SORRY=0')
print('R4_PARITY=3/3 SHA256='+hashlib.sha256(outputs[0]).hexdigest())
experiment = [extra.joinpath(label+i+'.txt').read_bytes() for label in ('block','moves') for i in '123']
if len(set(experiment)) != 1 or b'T13 112 13 0 0\n' not in experiment[0]:
    raise SystemExit('exploratory parity failed')
print('RIGID_PARITY=3/3 SHA256='+hashlib.sha256(experiment[0]).hexdigest())
for file in sorted([*extra.glob('*.cpp'),*extra.glob('*.py'),extra.joinpath('test.txt'),extra.joinpath('check.sh'),*verify.glob('*.py'), *verify.glob('*.cpp'), *verify.glob('*.sh'),
                    verify/'sets.txt',verify/'claims.txt',verify/'construction.txt',*(root/'lean').glob('*.lean')]):
    print(hashlib.sha256(file.read_bytes()).hexdigest(),file.relative_to(root))
