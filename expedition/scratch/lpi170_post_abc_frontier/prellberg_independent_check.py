import ast, re, sys, json, hashlib, subprocess
from fractions import Fraction as Q
from decimal import Decimal, localcontext
from pathlib import Path

base = Path('/tmp/prellberg_replay/prime-tail')


def read_text(path):
    with open(path, 'r', encoding='utf-8') as fh:
        return fh.read()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


# 1. AST zero-float audit
for fn in ['verify.py', 'patch.py']:
    src = read_text(base / fn)
    tree = ast.parse(src)
    floats = [n.lineno for n in ast.walk(tree)
              if isinstance(n, ast.Constant) and isinstance(n.value, float)]
    floatcalls = [n.lineno for n in ast.walk(tree)
                  if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)
                  and n.func.id == 'float']
    divs = [n.lineno for n in ast.walk(tree)
            if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Div)]
    mathimp = [n.lineno for n in ast.walk(tree)
               if isinstance(n, (ast.Import, ast.ImportFrom))
               and any(a.name == 'math' or a.name.startswith('math.')
                       for a in n.names)]
    print(f'AST {fn}: float_literals={floats} float_calls={floatcalls} '
          f'div_lines={divs} math_imports={mathimp}')

# 2. independent exact-rational certificate recomputation from archived log + checked-in changed.dat
log = read_text(base / 'fortyeight.log')
line = Q(re.search(r'^line_ub (\d+/\d+)$', log, re.M)[1])
tail = Q(re.search(r'remaining 0 K0_accepted_ub 0/1 K1_accepted_ub (\d+/\d+)', log)[1])
old_a = Q(17279991828882727034256, 17280000000000000000000)
old_b = Q(4423679998341573347235636, 4423680000000000000000000)
s = Q('1.00000073888263036')
data = list(map(int, read_text(base / 'changed.dat').split()))
require(data[:7] == [96, 17, 1, 4, 1, 100000, 1000000]
        and len(data) == 7 + 2 * 96**2 + 97**2, 'changed.dat header/length')
mass = sum(data[7:7 + 2 * 96**2])
require(mass == 1445362690, f'mass numerator {mass}')
require(max(old_a, tail) < old_b < 1, 'inherited angular bounds')
require(s * line < 2, 'line-load rescaling')


def atan(q, count):
    return sum(Q((-1)**j, (2*j + 1) * q**(2*j + 1)) for j in range(count))


pi_lo = 16 * atan(5, 18) - 4 * atan(239, 7)
require(s*s*old_b*3 < Q(303964, 10**6) * pi_lo**2, 'pi/angular rescaling')
bound = s * Q(mass, 921600000)
require(bound > Q('1.568320049862615'), 'claimed lower bound')
with localcontext() as ctx:
    ctx.prec = 70
    dec = Decimal(bound.numerator) / Decimal(bound.denominator)
print('mass numerator:', mass)
print('line_ub:', line, 'tail K1 ub:', tail)
print('s*line < 2:', s*line < 2,
      's^2*old_b*3 < (303964/10^6)*pi_lo^2:',
      s*s*old_b*3 < Q(303964, 10**6)*pi_lo**2)
print('EXACT bound fraction:', bound)
print('EXACT bound decimal:', dec)
print('EXACT bound > 1.568320049862615: True')

# 3. generated changed.dat identity vs checked-in artifact.
# Upstream patch.py deliberately refuses -O (it requires __debug__), so always
# regenerate in a fresh non-optimized isolated interpreter. This keeps all
# three R4 modes exercising the same artifact-identity check.
out = Path('/tmp/prellberg_generated')
out.mkdir(exist_ok=True)
subprocess.run(
    [sys.executable, '-I', '-B', '-W', 'error', str(base / 'patch.py'),
     '/tmp/prellberg_inputs', str(base / 'f2000000.json')],
    cwd=str(out), check=True)
gen = (out / 'changed.dat').read_bytes()
checked = (base / 'changed.dat').read_bytes()
print('generated changed.dat sha256:', hashlib.sha256(gen).hexdigest())
print('checked-in changed.dat sha256:', hashlib.sha256(checked).hexdigest())
print('generated == checked-in:', gen == checked)
require(gen == checked, 'generated changed.dat mismatch')

# 4. normalize replay log vs archived fortyeight.log (strip timing fields)
def norm(txt):
    txt = re.sub(r'elapsed_ns \d+', 'elapsed_ns X', txt)
    txt = re.sub(r'elapsed_s [0-9.]+', 'elapsed_s X', txt)
    txt = re.sub(r'ms/tri [0-9.]+', 'ms/tri X', txt)
    txt = re.sub(r'\nreal\t.*', '', txt, flags=re.S)
    return txt.strip()


replay = read_text(Path('/tmp/prellberg_replay/replay_run.log'))
replay = replay.split('\n\nreal\t')[0]
a, b = norm(replay), norm(log)
print('normalized replay == normalized archived fortyeight.log:', a == b)
if a != b:
    import difflib
    print('\n'.join(list(difflib.unified_diff(
        b.splitlines(), a.splitlines(), lineterm=''))[:40]))
require(a == b, 'replay transcript mismatch')
print('ALL INDEPENDENT PRELLBERG CHECKS PASSED')